// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Exceptions through many kinds of handlers.
#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>
#include <map>
#include <memory>

struct Tracer
{
	const char *name;
	Tracer(const char *name) : name(name) { printf("+%s ", name); }
	~Tracer() { printf("-%s ", name); }
};
struct Base { virtual ~Base() {} virtual int code() const { return 1; } };
struct Derived : Base { int value; Derived(int value) : value(value) {} int code() const override { return value; } };

__attribute__((noinline)) int thrower(int kind, double extra)
{
	Tracer tracer("thrower");
	switch (kind)
	{
	case 0: throw 42;
	case 1: throw Derived(7);
	case 2: throw std::runtime_error("message");
	case 3: throw "text";
	case 4: throw extra;
	case 5: throw std::string("string");
	}
	return kind;
}

__attribute__((noinline)) int catcher(int kind)
{
	int before = kind * 3;
	double number = kind / 2.0;
	try
	{
		Tracer tracer("inner");
		try { return thrower(kind, 2.5) + before; }
		catch (int value) { printf("int %d ", value); throw; }
		catch (const std::exception &error) { printf("exception %s ", error.what()); return -before; }
	}
	catch (const Base &base) { printf("base %d ", base.code()); }
	catch (int value) { printf("again %d %g ", value, number); }
	catch (const char *text) { printf("%s ", text); }
	catch (double value) { printf("%g ", value + number); }
	catch (...) { printf("unknown "); }
	return before;
}

__attribute__((noinline)) void nested(int depth)
{
	Tracer tracer(depth % 2 ? "odd" : "even");
	if (depth == 0)
		throw std::out_of_range("bottom");
	try { nested(depth - 1); }
	catch (const std::out_of_range &error)
	{
		if (depth == 3)
			throw std::logic_error(std::string(error.what()) + " at 3");
		throw;
	}
}

__attribute__((noinline)) int many(int a, int b, int c, int d, int e, int f, int g, int h, long double x)
{
	int sum = 0;
	for (int i = 0; i < 6; i++)
	{
		try { sum += thrower((a + i) % 7, x) * h; }
		catch (int value) { sum += value + g; }
		catch (double value) { sum += int(value * 10) + f; }
		catch (...) { sum -= b * c - d * e; }
	}
	return sum;
}

template <typename T> T checked(std::vector<T> &values, size_t index) { return values.at(index); }

int main()
{
	for (int kind = 0; kind < 7; kind++)
		printf("= %d\n", catcher(kind));
	try { nested(5); }
	catch (const std::exception &error) { printf("%s\n", error.what()); }
	printf("%d\n", many(1, 2, 3, 4, 5, 6, 7, 8, 9.5L));
	std::vector<int> values{3, 1, 2};
	std::map<std::string, int> names{{"one", 1}, {"two", 2}};
	try { printf("%d ", checked(values, 1)); printf("%d ", names.at("two")); printf("%d ", checked(values, 7)); }
	catch (const std::out_of_range &) { printf("range\n"); }
	try { printf("%d ", names.at("three")); }
	catch (const std::exception &error) { printf("missing\n"); }
	auto pointer = std::make_unique<Derived>(5);
	std::shared_ptr<Base> shared(new Derived(6));
	printf("%d %d %s\n", pointer->code(), shared->code(), std::to_string(3.25).c_str());
}
