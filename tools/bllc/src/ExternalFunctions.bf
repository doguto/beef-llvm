// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace bllc;

/// Functions of the C library that programs for GraphInterpreter may call.
static class ExternalFunctions
{
	[CLink]
	static extern int32 snprintf(char8* output, uint size, char8* format, ...);
	[CLink]
	static extern int32 vsnprintf(char8* output, uint size, char8* format, VAList* arguments);

	/// The va_list of the ABI. It gives functions a long double, which Beef does not have.
	[CRepr]
	struct VAList
	{
		public uint32 mGPOffset = 48;
		public uint32 mFPOffset = 176;
		public void* mOverflowArea;
		public void* mSaveArea;
	}

	[CLink]
	static extern int32 rand();
	[CLink]
	static extern void srand(uint32 seed);
	[CLink]
	static extern void* malloc(uint size);
	[CLink]
	static extern void free(void* memory);

	static StringView Text(int64 address) => .((char8*)(void*)(int)address);

	public static void Call(GraphInterpreter machine, StringView name)
	{
		int64 Arg(int index) => machine.GetInteger(index);
		void* Pointer(int index) => (void*)(int)machine.GetInteger(index);

		switch (name)
		{
		case "printf":
			Print(machine);
		case "puts":
			Console.Out.Write(Text(Arg(0)));
			Console.Out.Write("\n");
			machine.ReturnInteger(1);
		case "putchar":
			Console.Out.Write(scope String()..Append((char8)Arg(0)));
			machine.ReturnInteger((uint8)Arg(0));
		case "strlen":
			machine.ReturnInteger(Text(Arg(0)).Length);
		case "rand":
			machine.ReturnInteger(rand());
		case "srand":
			srand((.)Arg(0));
		case "malloc":
			machine.ReturnInteger((int)malloc((.)Arg(0)));
		case "free":
			free(Pointer(0));
		case "memcpy", "memmove":
			let dest = Arg(0);
			Internal.MemMove(Pointer(0), Pointer(1), (.)Arg(2));
			machine.ReturnInteger(dest);
		case "memset":
			let dest = Arg(0);
			Internal.MemSet(Pointer(0), (.)Arg(1), (.)Arg(2));
			machine.ReturnInteger(dest);
		case "qsort":
			Sort(machine);
		case "exit":
			Console.Out.Flush();
			Environment.Exit((.)Arg(0));
		case "fmod": Remainder(machine, .Double);
		case "fmodf": Remainder(machine, .Single);
		case "fmodl": Remainder(machine, .X87Extended);
		case "sqrt": machine.ReturnComputed(machine.GetFloat(0, .Double).Sqrt(), machine.GetFloat(0, .Double).IsNaN);
		case "sqrtf": machine.ReturnComputed(machine.GetFloat(0, .Single).Sqrt(), machine.GetFloat(0, .Single).IsNaN);
		case "sqrtl": machine.ReturnComputed(machine.GetFloat(0, .X87Extended).Sqrt(), machine.GetFloat(0, .X87Extended).IsNaN);
		default:
			machine.Unknown(name);
		}
	}

	static void Remainder(GraphInterpreter machine, FloatKind kind)
	{
		let a = machine.GetFloat(0, kind);
		let b = machine.GetFloat(1, kind);
		machine.ReturnComputed(a.Rem(b), a.IsNaN || b.IsNaN);
	}

	/// Keeps the order of equal elements, as glibc does.
	static void Sort(GraphInterpreter machine)
	{
		let first = (uint8*)(void*)(int)machine.GetInteger(0);
		let count = (int)machine.GetInteger(1);
		let size = (int)machine.GetInteger(2);
		let compare = (int)machine.GetInteger(3);
		let element = scope uint8[size]*;
		for (int i = 1; i < count; i++)
		{
			Internal.MemCpy(element, first + i * size, size);
			int position = i;
			while (position > 0)
			{
				machine.SetInteger(0, (int)(void*)(first + (position - 1) * size));
				machine.SetInteger(1, (int)(void*)element);
				machine.CallAddress(compare);
				if ((int32)machine.ReturnedInteger <= 0)
					break;
				Internal.MemCpy(first + position * size, first + (position - 1) * size, size);
				position--;
			}
			Internal.MemCpy(first + position * size, element, size);
		}
	}

	static void Print(GraphInterpreter machine)
	{
		let format = Text(machine.GetInteger(0));
		let output = scope String();
		int integer = 1, float = 0, onStack = 0;

		int64 NextInteger() mut
		{
			if (integer < 6)
				return machine.GetInteger(integer++);
			return machine.StackArgument(onStack++);
		}

		char8[512] buffer = ?;
		for (int i = 0; i < format.Length; i++)
		{
			if (format[i] != '%')
			{
				output.Append(format[i]);
				continue;
			}
			let specifier = scope String("%");
			i++;
			while (!format[i].IsLetter && (format[i] != '%'))
			{
				if (format[i] == '*')
					specifier.AppendF("{}", (int32)NextInteger());
				else
					specifier.Append(format[i]);
				i++;
			}
			bool isLongDouble = false;
			while ((format[i] == 'l') || (format[i] == 'h') || (format[i] == 'z') || (format[i] == 'L'))
			{
				isLongDouble |= format[i] == 'L';
				if (format[i] != 'L')
					specifier.Append(format[i]);
				i++;
			}
			specifier.Append(format[i]);
			switch (format[i])
			{
			case '%': output.Append('%');
			case 'a', 'e', 'f', 'g':
				if (isLongDouble)
				{
					onStack = (onStack + 1) & ~1;
					let bits = machine.GetFloat(onStack / 2, .X87Extended).mBits;
					onStack += 2;
					specifier.Insert(specifier.Length - 1, 'L');
					uint64[4] words = ?;
					let aligned = (uint64*)(void*)(((int)(void*)&words + 15) & ~15);
					aligned[0] = bits.GetWord(0);
					aligned[1] = bits.GetWord(1);
					VAList arguments = .() { mOverflowArea = aligned };
					vsnprintf(&buffer, 512, specifier.CStr(), &arguments);
					output.Append(&buffer);
					break;
				}
				double value;
				if (float < 8)
					value = BitConverter.Convert<uint64, double>(machine.GetFloat(float++, .Double).mBits.ZExtValue);
				else
					value = BitConverter.Convert<int64, double>(machine.StackArgument(onStack++));
				snprintf(&buffer, 512, specifier.CStr(), value);
				output.Append(&buffer);
			case 's':
				let text = NextInteger();
				if (specifier.Length == 2)
					output.Append(Text(text));
				else
				{
					snprintf(&buffer, 512, specifier.CStr(), (char8*)(void*)(int)text);
					output.Append(&buffer);
				}
			default:
				snprintf(&buffer, 512, specifier.CStr(), NextInteger());
				output.Append(&buffer);
			}
		}
		Console.Out.Write(output);
		machine.ReturnInteger(output.Length);
	}
}
