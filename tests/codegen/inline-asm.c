// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Inline assembly: constraints, modifiers, clobbers, flags and jumps.
#include <emmintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define NOINLINE __attribute__((noinline))

__asm__(".text\n.globl module_function\n.type module_function, @function\nmodule_function:\n\tleal 5(%rdi,%rdi), %eax\n\tret\n"
	".size module_function, .-module_function\n");
int module_function(int value);

static int counter = 3;
int table[4] = {10, 20, 30, 40};

NOINLINE int add(int a, int b)
{
	__asm__("addl %1, %0" : "+r"(a) : "r"(b) : "cc");
	return a;
}

NOINLINE uint64_t multiply(uint64_t a, uint64_t b, uint64_t *high)
{
	uint64_t low;
	__asm__("mulq %3" : "=a"(low), "=d"(*high) : "a"(a), "rm"(b) : "cc");
	return low;
}

NOINLINE int divide(int a, int b, int *rest)
{
	int quotient;
	__asm__("cltd\n\tidivl %3" : "=&a"(quotient), "=&d"(*rest) : "0"(a), "r"(b));
	return quotient;
}

NOINLINE void memory(int *array, long index, int value)
{
	__asm__ volatile("addl %1, %0\n\tincl %2" : "+m"(array[index]) : "ri"(value), "m"(counter) : "memory");
}

NOINLINE int modifiers(int x)
{
	int result;
	char low;
	__asm__("movb %b1, %b0\n\tmovzbl %h1, %k0\n\tmovw %w0, %w0\n\tmovq %q0, %q0" : "=Q"(result) : "Q"(x));
	__asm__("setnz %0 # %c1 %a2 %n1" : "=q"(low) : "i"(12), "r"(&x));
	__asm__("leal %c1(%0), %0" : "+r"(result) : "i"(100));
	__asm__("addl $%n1, %0" : "+r"(result) : "i"(7));
	return result;
}

NOINLINE int flags(unsigned a, unsigned b)
{
	_Bool below, zero;
	int sign;
	__asm__("cmpl %4, %3" : "=@ccb"(below), "=@ccz"(zero), "=@ccs"(sign) : "r"(a), "r"(b));
	return below | zero << 1 | sign << 2;
}

NOINLINE double vectors(double a, float b, __m128i c, int *sum)
{
	double result;
	float half = 0.5f;
	__m128i doubled;
	__asm__("addsd %2, %0" : "=x"(result) : "0"(a), "x"(a) : "xmm3");
	__asm__("mulss %1, %0" : "+x"(half) : "xm"(b));
	__asm__("paddd %1, %0" : "=x"(doubled) : "x"(c), "0"(c));
	int parts[4];
	memcpy(parts, &doubled, 16);
	*sum = parts[0] + parts[1] * 10 + parts[2] * 100 + parts[3] * 1000;
	return result + half;
}

NOINLINE int jump(int x)
{
	__asm__ goto("testl %0, %0\n\tjz %l[zero]\n\tjs %l[negative]" : : "r"(x) : "cc" : zero, negative);
	return 1;
zero:
	return 0;
negative:
	return -1;
}

NOINLINE int clobbers(int a, int b, int c, int d)
{
	int e = a * b, f = b * c, g = c * d, h = a * d;
	__asm__ volatile("xorl %%ebx, %%ebx\n\txorl %%r12d, %%r12d\n\txorl %%r13d, %%r13d\n\txorl %%r14d, %%r14d\n\txorl %%r15d, %%r15d\n\txorl %%eax, %%eax\n\t"
		"xorl %%ecx, %%ecx\n\txorl %%edx, %%edx\n\txorl %%esi, %%esi\n\txorl %%edi, %%edi"
		: : : "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r12", "r13", "r14", "r15", "cc");
	return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h;
}

NOINLINE long loop(long count)
{
	long sum = 0;
	__asm__("1:\taddq %1, %0\n\tdecq %1\n\tjnz 1b" : "+r"(sum), "+c"(count) : : "cc");
	return sum;
}

static NOINLINE long callee(long a, long b)
{
	return a * 100 + b;
}

NOINLINE long call(long a, long b)
{
	long result;
	__asm__("call %P3" : "=a"(result), "+D"(a), "+S"(b) : "i"(callee) : "rcx", "rdx", "r8", "r9", "r10", "r11", "cc", "memory");
	return result;
}

struct Pair
{
	short a, b;
};

NOINLINE struct Pair aggregate(struct Pair pair)
{
	__asm__("roll $16, %0" : "+r"(pair));
	return pair;
}

NOINLINE unsigned __int128 wide(unsigned __int128 value)
{
	__asm__("xchgq %%rax, %%rdx" : "+A"(value));
	return value;
}

NOINLINE const char *section(void)
{
	const char *text;
	__asm__(".pushsection .rodata.text,\"a\",@progbits\n.Ltext%=:\n\t.asciz \"from a section\"\n.popsection\n\tleaq .Ltext%=(%%rip), %0" : "=r"(text));
	return text;
}

NOINLINE int variants(int x)
{
	__asm__("{addl %1, %0|add %0, %1}" : "+r"(x) : "g"(9));
	return x;
}

int main(void)
{
	uint64_t high;
	int rest, sum;
	printf("%d %d\n", module_function(4), add(3, 4));
	uint64_t low = multiply(0x123456789ABCDEFull, 0xFEDCBA9876543210ull, &high);
	printf("%llx %llx\n", (unsigned long long)low, (unsigned long long)high);
	int quotient = divide(-100, 7, &rest);
	printf("%d %d\n", quotient, rest);
	memory(table, 2, 5);
	printf("%d %d\n", table[2], counter);
	printf("%d\n", modifiers(0x1234));
	printf("%d %d %d\n", flags(1, 2), flags(2, 2), flags(3, 2));
	double result = vectors(1.25, 3.0f, _mm_set_epi32(4, 3, 2, 1), &sum);
	printf("%f %d\n", result, sum);
	printf("%d %d %d\n", jump(0), jump(-5), jump(5));
	printf("%d %ld %ld\n", clobbers(1, 2, 3, 4), loop(10), call(12, 34));
	struct Pair pair = aggregate((struct Pair){1, 2});
	unsigned __int128 swapped = wide(((unsigned __int128)7 << 64) | 9);
	printf("%d %d %llu %llu\n", pair.a, pair.b, (unsigned long long)swapped, (unsigned long long)(swapped >> 64));
	printf("%s %d\n", section(), variants(1));
	return 0;
}
