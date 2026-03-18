// SPDX-License-Identifier: BSD-3-Clause
#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <unistd.h>

static size_t g_page_sz;

static inline size_t page_size_(void)
{
	if (!g_page_sz)
		g_page_sz = (size_t)sysconf(_SC_PAGESIZE);
	return g_page_sz;
}
static inline uint64_t page_floor(uint64_t v)
{
	size_t ps = page_size_();

	return v & ~((uint64_t)ps - 1ULL);
}
static inline uint64_t page_ceil(uint64_t v)
{
	size_t ps = page_size_();

	return (v + ps - 1ULL) & ~((uint64_t)ps - 1ULL);
}

static void *map_file_ro(const char *path, size_t *out_sz)
{
	int fd = open(path, O_RDONLY);

	if (fd < 0) {
		perror("open");
		return NULL;
	}
	struct stat st;

	if (fstat(fd, &st) < 0) {
		perror("fstat");
		close(fd);
		return NULL;
	}
	if (st.st_size <= 0) {
		close(fd);
		errno = EINVAL;
		return NULL;
	}
	void *p = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);

	if (p == MAP_FAILED) {
		perror("mmap");
		close(fd);
		return NULL;
	}
	close(fd);

	if (out_sz)
		*out_sz = (size_t)st.st_size;
	return p;
}

typedef struct {
	void *file;
	size_t file_sz;
	const Elf64_Ehdr *eh;
	const Elf64_Phdr *ph;
} elf_ctx_t;

static void validate_or_die(const elf_ctx_t *e)
{
	if (!e || !e->eh || e->file_sz < sizeof(Elf64_Ehdr)) {
		+fprintf(stderr, "Not a valid ELF file\n");
		exit(3);
	}
	const unsigned char *id = e->eh->e_ident;

	if (!(id[EI_MAG0] == ELFMAG0 && id[EI_MAG1] == ELFMAG1 && id[EI_MAG2] == ELFMAG2 && id[EI_MAG3] == ELFMAG3)) {
		+fprintf(stderr, "Not a valid ELF file\n");
		exit(3);
	}
	if (id[EI_CLASS] != ELFCLASS64) {
		fprintf(stderr, "Not a 64-bit ELF\n");
		exit(4);
	}
}

static uint64_t at_phdr_runtime(const Elf64_Ehdr *eh, const Elf64_Phdr *ph, uint64_t load_base)
{
	int i;

	for (i = 0; i < eh->e_phnum; i++) {
		if (ph[i].p_type == PT_PHDR)
			return load_base + ph[i].p_vaddr;
	}
	size_t ph_bytes = (size_t)eh->e_phnum * (size_t)eh->e_phentsize;

	for (i = 0; i < eh->e_phnum; i++) {
		if (ph[i].p_type != PT_LOAD)
			continue;
		uint64_t off = ph[i].p_offset;
		uint64_t end = ph[i].p_offset + ph[i].p_filesz;

		if (eh->e_phoff >= off && (eh->e_phoff + ph_bytes) <= end) {
			uint64_t delta = eh->e_phoff - off;

			return load_base + ph[i].p_vaddr + delta;
		}
	}
	return 0;
}
static uint64_t map_segments(const elf_ctx_t *e)
{
	const Elf64_Ehdr *eh = e->eh;
	const Elf64_Phdr *ph = e->ph;

	uint64_t min_v = UINT64_MAX, max_v = 0;
	int have_load = 0;

	for (int i = 0; i < eh->e_phnum; i++) {
		if (ph[i].p_type != PT_LOAD)
			continue;
		have_load = 1;
		uint64_t s = page_floor(ph[i].p_vaddr);
		uint64_t t = page_ceil(ph[i].p_vaddr + ph[i].p_memsz);

		if (s < min_v)
			min_v = s;

		if (t > max_v)
			max_v = t;
	}
	if (!have_load)
		return 0;

	size_t span = (size_t)(max_v - min_v);
	uint64_t load_base = 0;

	if (eh->e_type == ET_DYN) {
		void *r = mmap(NULL, span ? span : page_size_(), PROT_READ | PROT_WRITE | PROT_EXEC,
			       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

		if (r == MAP_FAILED) {
			perror("mmap span");
			exit(1);
		}
		load_base = (uint64_t)(uintptr_t)r - min_v; }
	else {
		void *r = mmap((void *)(uintptr_t)min_v, span ? span : page_size_(), PROT_READ | PROT_WRITE | PROT_EXEC,
			       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);

		if (r == MAP_FAILED) {
			perror("mmap fixed ET_EXEC");
			exit(1);
		}
		load_base = 0;
	}
	for (int i = 0; i < eh->e_phnum; i++) {
		if (ph[i].p_type != PT_LOAD)
			continue;

		uint64_t vaddr = load_base + ph[i].p_vaddr;
		uint64_t filesz = ph[i].p_filesz;
		uint64_t memsz = ph[i].p_memsz;
		uint64_t off = ph[i].p_offset;

		if (memsz == 0)
			continue;
		if (filesz) {
			if (off + filesz > e->file_sz) {
				fprintf(stderr, "Not a valid ELF file\n");
				exit(3);
			}
			memcpy((void *)(uintptr_t)vaddr, (const char *)e->file + off, (size_t)filesz);
		}
		if (memsz > filesz)
			memset((void *)(uintptr_t)(vaddr + filesz), 0, (size_t)(memsz - filesz));

		uint64_t seg_lo = page_floor(vaddr);
		uint64_t seg_hi = page_ceil(vaddr + memsz);
		size_t len = (size_t)(seg_hi - seg_lo);
		int prot = 0;

		if (ph[i].p_flags & PF_R)
			prot |= PROT_READ;

		if (ph[i].p_flags & PF_W)
			prot |= PROT_WRITE;

		if (ph[i].p_flags & PF_X)
			prot |= PROT_EXEC;

		if (mprotect((void *)(uintptr_t)seg_lo, len, prot) < 0) {
			perror("mprotect");
			exit(1);
		}
	}

	return load_base;
}

struct new_stack {
	void *sp;
};

static struct new_stack build_stack(const Elf64_Ehdr *eh, const Elf64_Phdr *ph, uint64_t load_base, int argc,
				    char **argv, char **envp, uint64_t entry_runtime)
{
	const size_t STACK_SZ = 8 * 1024 * 1024;
	uint8_t *stk = mmap(NULL, STACK_SZ, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

	if (stk == MAP_FAILED) {
		perror("mmap stack");
		exit(1);
	}
	uint8_t *sp = stk + STACK_SZ;

	int envc = 0;

	while (envp && envp[envc])
		envc++;

	char **argv_ptrs = alloca((size_t)(argc + 1) * sizeof(char *));
	char **envp_ptrs = alloca((size_t)(envc + 1) * sizeof(char *));

	for (int i = argc - 1; i >= 0; i--) {
		size_t L = strlen(argv[i]) + 1;

		sp -= L;
		memcpy(sp, argv[i], L);
		argv_ptrs[i] = (char *)sp;
	}
	argv_ptrs[argc] = NULL;

	for (int i = envc - 1; i >= 0; i--) {
		size_t L = strlen(envp[i]) + 1;

		sp -= L;
		memcpy(sp, envp[i], L);
		envp_ptrs[i] = (char *)sp;
	}
	if (envc)
		envp_ptrs[envc] = NULL;

	sp = (uint8_t *)((uintptr_t)sp & ~0xFULL);
	sp -= 16;
	uint8_t *rand16 = sp;

	if (getrandom(rand16, 16, 0) != 16) {
		for (int i = 0; i < 16; i++)
			rand16[i] = (uint8_t)(0xA5 ^ (i * 13));
	}

#define PUSH64(v)                                                                                                      \
	do {                                                                                                            \
		sp -= 8;                                                                                               \
		*(uint64_t *)sp = (uint64_t)(v);                                                                       \
	} while (0)
	PUSH64(0);
	PUSH64(AT_NULL);
	PUSH64((uint64_t)0);
	PUSH64(AT_SECURE);
	PUSH64((uint64_t)rand16);
	PUSH64(AT_RANDOM);
	PUSH64((uint64_t)((eh->e_type == ET_DYN) ? load_base : 0));
	PUSH64(AT_BASE);
	PUSH64((uint64_t)entry_runtime);
	PUSH64(AT_ENTRY);
	PUSH64((uint64_t)page_size_());
	PUSH64(AT_PAGESZ);

	uint64_t phdr_rt = at_phdr_runtime(eh, ph, load_base);

	PUSH64((uint64_t)phdr_rt);
	PUSH64(AT_PHDR);
	PUSH64((uint64_t)eh->e_phentsize);
	PUSH64(AT_PHENT);
	PUSH64((uint64_t)eh->e_phnum);
	PUSH64(AT_PHNUM);
	PUSH64(0);

	for (int i = envc - 1; i >= 0; i--)
		PUSH64((uint64_t)(uintptr_t)envp_ptrs[i]);

	PUSH64(0);

	for (int i = argc - 1; i >= 0; i--)
		PUSH64((uint64_t)(uintptr_t)argv_ptrs[i]);

	if ((((uintptr_t)sp) & 0xF) != 0)
		PUSH64(0);
	PUSH64((uint64_t)argc);

	uintptr_t rsp = (uintptr_t)sp;
#undef PUSH64
	struct new_stack ns = {(void *)rsp};
	return ns;
}

static _Noreturn void jump_to(uint64_t entry, void *rsp)
{
	__asm__ __volatile__("mov %0, %%rsp\n"
			     "xor %%rbp, %%rbp\n"
			     "jmp *%1\n"
			     :
			     : "r"(rsp), "r"(entry)
			     : "memory");
	__builtin_unreachable();
}

int main(int argc, char **argv, char **envp)
{
	if (argc < 2) {
		fprintf(stderr, "Usage: %s <static-elf-binary> [args...]\n", argv[0]);
		return 1;
	}

	size_t fsz = 0;
	void *file = map_file_ro(argv[1], &fsz);

	if (!file)
		return 1;

	elf_ctx_t E;

	E.file = file;
	E.file_sz = fsz;
	E.eh = (const Elf64_Ehdr *)file;

	validate_or_die(&E);

	size_t need = (size_t)E.eh->e_phoff + (size_t)E.eh->e_phnum * (size_t)E.eh->e_phentsize;

	if (need > E.file_sz) {
		fprintf(stderr, "Not a valid ELF file\n");
		exit(3);
	}
	E.ph = (const Elf64_Phdr *)((const char *)file + E.eh->e_phoff);

	uint64_t base = map_segments(&E);
	uint64_t entry = base + E.eh->e_entry;

	int new_argc = argc - 1;
	char **new_argv = &argv[1];

	struct new_stack ns = build_stack(E.eh, E.ph, base, new_argc, new_argv, envp, entry);

	jump_to(entry, ns.sp);
}
