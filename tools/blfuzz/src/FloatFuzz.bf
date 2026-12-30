// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using BeefLLVM.ADT;

namespace blfuzz;

static class FloatFuzz
{
	const FloatKind[?] cKinds = .(.Half, .BFloat, .Single, .Double, .X87Extended, .Quad);
	const StringView[?] cNames = .("half", "bfloat", "float", "double", "x86_fp80", "fp128");

	static APFloat RandomFloat(Random rand, FloatKind kind, int nearExponent)
	{
		int size = kind.SizeInBits;
		switch (rand.Next(24))
		{
		case 0: return .Zero(kind, rand.Next(2) == 0);
		case 1: return .Infinity(kind, rand.Next(2) == 0);
		case 2: return .QuietNaN(kind);
		case 3: return .Largest(kind, rand.Next(2) == 0);
		case 4, 5: return .FromInt(kind, .(32, (uint64)rand.Next(100000)), true);
		}
		APInt mantissa = APInt(128, Span<uint64>(scope uint64[2](rand.NextU64(), rand.NextU64()))).Trunc(kind.MantissaBits);
		if (rand.Next(3) == 0)
			mantissa &= .HighBitsSet(mantissa.Width, 1 + rand.Next((int32)mantissa.Width));
		int maxBiased = (1 << kind.ExponentBits) - 1;
		int exponent;
		switch (rand.Next(8))
		{
		case 0: exponent = 0;
		case 1: exponent = 1 + rand.Next((int32)maxBiased - 1);
		default: exponent = Math.Clamp(nearExponent + rand.Next((int32)kind.Precision * 2) - kind.Precision, 1, maxBiased - 1);
		}
		if (kind.HasExplicitIntegerBit)
			mantissa = mantissa.WithBit(63, exponent != 0);
		APInt bits = mantissa.ZExt(size) | APInt(size, (uint64)exponent).Shl(kind.MantissaBits);
		return .(kind, bits.WithBit(size - 1, rand.Next(2) == 0));
	}

	public static void Run(Random rand, int count, String ir, String expected)
	{
		for (int n < count)
		{
			let index = rand.Next(cKinds.Count);
			let kind = cKinds[index];
			let type = scope String(cNames[index]);
			let maxBiased = (1 << kind.ExponentBits) - 1;
			let near = (rand.Next(3) == 0) ? 1 + rand.Next((int32)maxBiased - 1) : kind.MaxExponent;
			let a = RandomFloat(rand, kind, near);
			let b = RandomFloat(rand, kind, near);
			let c = RandomFloat(rand, kind, near);
			let op = scope String();
			let resultType = scope String(type);
			let result = scope String();

			void Binary(StringView name, APFloat value)
			{
				op.AppendF($"{name} {type} {a}, {b}");
				value.ToIRString(result);
			}
			void Unary(StringView name, APFloat value)
			{
				op.AppendF($"call {type} @llvm.{name}.{Suffix(kind)}({type} {a})");
				value.ToIRString(result);
			}
			void Compare(StringView name, bool value)
			{
				op.AppendF($"fcmp {name} {type} {a}, {b}");
				resultType.Set("i1");
				result.Append(value ? "true" : "false");
			}
			let order = a.Compare(b);
			int choice = rand.Next(20);
			// Upstream folds these intrinsics for the formats the host can evaluate only.
			if ((choice >= 11) && (choice <= 15) && (kind != .Half) && (kind != .Single) && (kind != .Double))
				choice = 0;
			switch (choice)
			{
			case 0, 1: Binary("fadd", a.Add(b));
			case 2, 3: Binary("fsub", a.Sub(b));
			case 4: Binary("fmul", a.Mul(b));
			case 5: Binary("fdiv", a.Div(b));
			case 6: Binary("frem", a.Rem(b));
			case 7: Compare("olt", order == .Less);
			case 8: Compare("uge", order != .Less);
			case 9: Compare("oeq", order == .Equal);
			case 10:
				op.AppendF($"call {type} @llvm.fma.{Suffix(kind)}({type} {a}, {type} {b}, {type} {c})");
				a.FusedMulAdd(b, c).ToIRString(result);
			case 11: Unary("floor", a.RoundToIntegral(.TowardNegative));
			case 12: Unary("ceil", a.RoundToIntegral(.TowardPositive));
			case 13: Unary("trunc", a.RoundToIntegral(.TowardZero));
			case 14: Unary("round", a.RoundToIntegral(.NearestTiesToAway));
			case 15: Unary("rint", a.RoundToIntegral(.NearestTiesToEven));
			case 16:
				let to = rand.Next(cKinds.Count);
				let toKind = cKinds[to];
				if (toKind.SizeInBits == kind.SizeInBits)
					Binary("fadd", a.Add(b));
				else
				{
					op.AppendF($"{(toKind.SizeInBits > kind.SizeInBits) ? "fpext" : "fptrunc"} {type} {a} to {cNames[to]}");
					resultType.Set(cNames[to]);
					a.Convert(toKind).ToIRString(result);
				}
			case 17:
				let value = APInt(128, Span<uint64>(scope uint64[2](rand.NextU64(), rand.NextU64()))).AShr(rand.Next(128));
				bool isSigned = rand.Next(2) == 0;
				op.AppendF($"{isSigned ? "sitofp" : "uitofp"} i128 {value} to {type}");
				APFloat.FromInt(kind, value, isSigned).ToIRString(result);
			case 18:
				bool isSigned = rand.Next(2) == 0;
				if (a.ToInt(64, isSigned) case .Ok(let value))
				{
					op.AppendF($"{isSigned ? "fptosi" : "fptoui"} {type} {a} to i64");
					resultType.Set("i64");
					value.ToString(result, 10, true);
				}
				else
					Binary("fmul", a.Mul(b));
			case 19:
				// Correctly rounded decimal input. Only double has decimal literals for every value.
				let text = scope String();
				if (rand.Next(2) == 0)
					text.Append('-');
				for (int digits = 1 + rand.Next(25); digits > 0; digits--)
					text.Append((char8)('0' + rand.Next(10)));
				text.AppendF($".{rand.Next(100000)}e{rand.Next(660) - 340}");
				type.Set("double");
				resultType.Set("double");
				op.AppendF($"fadd double {text}, -0.0");
				APFloat.Parse(.Double, text).Value.ToIRString(result);
			}
			ir.AppendF($"define {resultType} @t{n}() {{\n  %r = {op}\n  ret {resultType} %r\n}}\n");
			expected.AppendF($"  ret {resultType} {result}\n");
			APInt.ReleaseArena();
		}
		for (let name in StringView[?]("fma", "floor", "ceil", "trunc", "round", "rint"))
		{
			for (int i < cKinds.Count)
			{
				let type = cNames[i];
				let operands = (name == "fma") ? scope:: $"{type}, {type}, {type}" : scope:: $"{type}";
				ir.AppendF($"declare {type} @llvm.{name}.{Suffix(cKinds[i])}({operands})\n");
			}
		}
	}

	static StringView Suffix(FloatKind kind)
	{
		switch (kind)
		{
		case .Half: return "f16";
		case .BFloat: return "bf16";
		case .Single: return "f32";
		case .Double: return "f64";
		case .X87Extended: return "f80";
		default: return "f128";
		}
	}
}
