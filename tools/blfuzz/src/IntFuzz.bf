// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using BeefLLVM.ADT;

namespace blfuzz;

static class IntFuzz
{
	const int[?] cWidths = .(1, 7, 8, 16, 31, 32, 33, 63, 64, 65, 96, 127, 128, 129, 192, 256, 300);

	/// Mixes uniformly random values with the edge cases carries and signs depend on.
	static APInt RandomInt(Random rand, int width)
	{
		switch (rand.Next(8))
		{
		case 0: return .Zero(width);
		case 1: return .AllOnes(width);
		case 2: return .SignedMin(width);
		case 3: return .SignedMax(width);
		case 4: return .(width, (uint64)rand.Next(16));
		}
		let words = scope uint64[5];
		for (var word in ref words)
			word = rand.NextU64();
		let value = APInt(width, Span<uint64>(words));
		// Short magnitudes and long runs of equal bits exercise the division estimates.
		switch (rand.Next(4))
		{
		case 0: return value.LShr(rand.Next((int32)width));
		case 1: return value.AShr(rand.Next((int32)width));
		default: return value;
		}
	}

	public static void Run(Random rand, int count, String ir, String expected)
	{
		let declared = scope System.Collections.HashSet<String>();
		defer { ClearAndDeleteItems!(declared); }
		let body = scope String();

		for (int n < count)
		{
			let width = cWidths[rand.Next(cWidths.Count)];
			let a = RandomInt(rand, width);
			var b = RandomInt(rand, width);
			String result = scope .();
			String type = scope $"i{width}";
			String resultType = scope String(type);
			String op = scope .();
			String prelude = scope .();
			void Value(APInt value) { value.ToString(result, 10, true); }
			void Flag(bool value) { resultType.Set("i1"); result.Append(value ? "true" : "false"); }
			void Intrinsic(StringView name, StringView operands, StringView paramTypes)
			{
				op.AppendF($"call {type} @llvm.{name}.{type}({operands})");
				let decl = new $"declare {type} @llvm.{name}.{type}({paramTypes})\n";
				if (!declared.Add(decl))
					delete decl;
			}
			let aText = scope String(); a.ToString(aText, 10, true);
			var bText = scope String(); b.ToString(bText, 10, true);
			void Binary(StringView name, APInt value)
			{
				op.AppendF($"{name} {type} {aText}, {bText}");
				Value(value);
			}
			void Compare(StringView name, bool value)
			{
				op.AppendF($"icmp {name} {type} {aText}, {bText}");
				Flag(value);
			}
			void BinaryIntrinsic(StringView name, APInt value)
			{
				Intrinsic(name, scope $"{type} {aText}, {type} {bText}", scope $"{type}, {type}");
				Value(value);
			}
			void Convert(StringView name, int toWidth, APInt value)
			{
				resultType.Set(scope $"i{toWidth}");
				op.AppendF($"{name} {type} {aText} to {resultType}");
				Value(value);
			}
			// Upstream does not fold the shl.sat intrinsics, so this spells out their definition.
			void SaturatingShift(StringView shiftBack, APInt limit, APInt value)
			{
				prelude.AppendF($"  %s = shl {type} {aText}, {bText}\n  %b = {shiftBack} {type} %s, {bText}\n");
				prelude.AppendF($"  %c = icmp eq {type} %b, {aText}\n");
				op.AppendF($"select i1 %c, {type} %s, {type} {limit}");
				Value(value);
			}
			void SetB(APInt value)
			{
				b = value;
				b.ToString(bText..Clear(), 10, true);
			}

			let kind = rand.Next(36);
			if ((kind >= 6) && (kind <= 9))
			{
				// Division by zero and SignedMin / -1 are undefined in IR.
				if (b.IsZero || (a.IsSignedMin && b.IsAllOnes))
					SetB(.(width, 1));
			}
			if (((kind >= 10) && (kind <= 12)) || (kind == 25) || (kind == 26))
				SetB(.(width, (uint64)rand.Next((int32)Math.Min(width, 1 << Math.Min(width, 20)))));
			switch (kind)
			{
			case 0: Binary("add", a + b);
			case 1: Binary("sub", a - b);
			case 2: Binary("mul", a * b);
			case 3: Binary("and", a & b);
			case 4: Binary("or", a | b);
			case 5: Binary("xor", a ^ b);
			case 6: Binary("udiv", a.UDiv(b));
			case 7: Binary("urem", a.URem(b));
			case 8: Binary("sdiv", a.SDiv(b));
			case 9: Binary("srem", a.SRem(b));
			case 10: Binary("shl", a.Shl(b));
			case 11: Binary("lshr", a.LShr(b));
			case 12: Binary("ashr", a.AShr(b));
			case 13: Compare("ult", a.ULt(b));
			case 14: Compare("sle", a.SLe(b));
			case 15: Compare("sgt", a.SGt(b));
			case 16: Compare("eq", a == b);
			case 17: BinaryIntrinsic("umin", APInt.UMin(a, b));
			case 18: BinaryIntrinsic("umax", APInt.UMax(a, b));
			case 19: BinaryIntrinsic("smin", APInt.SMin(a, b));
			case 20: BinaryIntrinsic("smax", APInt.SMax(a, b));
			case 21: BinaryIntrinsic("uadd.sat", a.UAddSat(b));
			case 22: BinaryIntrinsic("sadd.sat", a.SAddSat(b));
			case 23: BinaryIntrinsic("usub.sat", a.USubSat(b));
			case 24: BinaryIntrinsic("ssub.sat", a.SSubSat(b));
			case 25: SaturatingShift("lshr", .AllOnes(width), a.UShlSat(b));
			case 26: SaturatingShift("ashr", a.IsNegative ? .SignedMin(width) : .SignedMax(width), a.SShlSat(b));
			case 27:
				Intrinsic("ctpop", scope $"{type} {aText}", type);
				Value(.(width, (uint64)a.PopCount()));
			case 28:
				Intrinsic("ctlz", scope $"{type} {aText}, i1 false", scope $"{type}, i1");
				Value(.(width, (uint64)a.CountLeadingZeros()));
			case 29:
				Intrinsic("cttz", scope $"{type} {aText}, i1 false", scope $"{type}, i1");
				Value(.(width, (uint64)a.CountTrailingZeros()));
			case 30:
				Intrinsic("bitreverse", scope $"{type} {aText}", type);
				Value(a.ReverseBits());
			case 31:
				if (width % 16 == 0)
				{
					Intrinsic("bswap", scope $"{type} {aText}", type);
					Value(a.ByteSwap());
				}
				else
					Binary("add", a + b);
			case 32:
				let by = rand.Next((int32)width);
				Intrinsic("fshl", scope $"{type} {aText}, {type} {aText}, {type} {APInt(width, (uint64)by)}", scope $"{type}, {type}, {type}");
				Value(a.RotL((int)(APInt(width, (uint64)by).ZExtValue)));
			case 33: Convert("zext", width + 40, a.ZExt(width + 40));
			case 34: Convert("sext", width + 70, a.SExt(width + 70));
			case 35:
				if (width > 1)
				{
					let toWidth = 1 + rand.Next((int32)width - 1);
					if (toWidth == 1)
						Binary("sub", a - b);
					else
						Convert("trunc", toWidth, a.Trunc(toWidth));
				}
				else
					Binary("xor", a ^ b);
			}
			// The IR printer spells i1 values as words.
			if ((resultType == "i1") && (result == "0"))
				result.Set("false");
			else if ((resultType == "i1") && ((result == "-1") || (result == "1")))
				result.Set("true");
			body.AppendF($"define {resultType} @t{n}() {{\n{prelude}  %r = {op}\n  ret {resultType} %r\n}}\n");
			expected.AppendF($"  ret {resultType} {result}\n");
			APInt.ReleaseArena();
		}
		for (let decl in declared)
			ir.Append(decl);
		ir.Append(body);
	}
}
