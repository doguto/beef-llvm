// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/MC/MCExpr.cpp and llvm/include/llvm/MC/MCValue.h
using System;

namespace BeefLLVM.MC;

/// The value of an expression: mAddSym - mSubSym + mConstant, with a relocation specifier such as @PLT.
struct MCValue
{
	public MCSymbol mAddSym;
	public MCSymbol mSubSym;
	public int64 mConstant;
	public uint16 mSpecifier;

	public this(int64 constant)
	{
		this = default;
		mConstant = constant;
	}

	public this(MCSymbol addSym, MCSymbol subSym, int64 constant, uint16 specifier = 0)
	{
		mAddSym = addSym;
		mSubSym = subSym;
		mConstant = constant;
		mSpecifier = specifier;
	}

	public bool IsAbsolute => (mAddSym == null) && (mSubSym == null);
}

/// An expression over symbols that the assembler or the linker evaluates. Immutable, owned by the MCContext it was created in.
abstract class MCExpr
{
	public enum Kind : uint8
	{
		case Binary, Constant, SymbolRef, Unary, Register, Target;
	}

	public readonly Kind mKind;
	/// Where it is in the source, if that is known.
	public char8* mLocation;

	protected this(Kind kind)
	{
		mKind = kind;
	}

	static int GetPrecedence(MCBinaryExpr.Opcode opcode) => ((opcode == .Add) || (opcode == .Sub)) ? 1 : 0;

	/// Writes the expression in assembly syntax.
	public void Print(String strBuffer, MCAsmInfo asmInfo, int surroundingPrec = 0)
	{
		const int cMaxPrec = 9;
		switch (mKind)
		{
		case .Target: ((MCTargetExpr)this).PrintTarget(strBuffer, asmInfo);
		case .Constant:
			let number = (MCConstantExpr)this;
			switch (number.mHexSize)
			{
			case 0: number.mValue.ToString(strBuffer);
			case 1: strBuffer.AppendF("0x{:x2}", (uint64)number.mValue);
			case 2: strBuffer.AppendF("0x{:x4}", (uint64)number.mValue);
			case 4: strBuffer.AppendF("0x{:x8}", (uint64)number.mValue);
			case 8: strBuffer.AppendF("0x{:x16}", (uint64)number.mValue);
			default: strBuffer.AppendF("0x{:x}", (uint64)number.mValue);
			}
		case .SymbolRef:
			let symbolRef = (MCSymbolRefExpr)this;
			asmInfo.PrintName(strBuffer, symbolRef.mSymbol.mName);
			if (symbolRef.mSpecifier != 0)
				strBuffer.Append("@", asmInfo.GetSpecifierName(symbolRef.mSpecifier));
		case .Register:
			if (asmInfo.mAssemblerDialect == 0)
				strBuffer.Append('%');
			strBuffer.Append(((MCRegisterExpr)this).mName);
		case .Unary:
			let unary = (MCUnaryExpr)this;
			switch (unary.mOpcode)
			{
			case .LNot: strBuffer.Append('!');
			case .Minus: strBuffer.Append('-');
			case .Not: strBuffer.Append('~');
			case .Plus: strBuffer.Append('+');
			}
			unary.mExpr.Print(strBuffer, asmInfo, cMaxPrec);
		case .Binary:
			let binary = (MCBinaryExpr)this;
			let prec = GetPrecedence(binary.mOpcode);
			let paren = prec < surroundingPrec;
			if (paren)
				strBuffer.Append('(');
			let subPrec = (prec != 0) ? prec : cMaxPrec;
			binary.mLHS.Print(strBuffer, asmInfo, subPrec);
			// "X-42" instead of "X+-42"
			let constant = binary.mRHS as MCConstantExpr;
			if ((binary.mOpcode == .Add) && (constant != null) && (constant.mValue < 0))
				constant.mValue.ToString(strBuffer);
			else
			{
				strBuffer.Append(binary.mOpcode.Text);
				binary.mRHS.Print(strBuffer, asmInfo, subPrec + 1);
			}
			if (paren)
				strBuffer.Append(')');
		}
	}

	/// The value if it does not depend on where the linker puts things. Without an assembler only constants and symbols equated to them are known.
	public bool EvaluateAsAbsolute(out int64 result, MCAssembler assembler = null) => EvaluateAsAbsolute(out result, assembler, false);

	/// Like EvaluateAsAbsolute, for places where symbol differences must not depend on relocations, such as .size.
	public bool EvaluateKnownAbsolute(out int64 result, MCAssembler assembler) => EvaluateAsAbsolute(out result, assembler, true);

	bool EvaluateAsAbsolute(out int64 result, MCAssembler assembler, bool inSet)
	{
		if (let constant = this as MCConstantExpr)
		{
			result = constant.mValue;
			return true;
		}
		let isRelocatable = Evaluate(let value, assembler, inSet);
		result = value.mConstant;
		return isRelocatable && value.IsAbsolute && (value.mSpecifier == 0);
	}

	/// The value in the form a relocation can express.
	public bool EvaluateAsRelocatable(out MCValue result, MCAssembler assembler) => Evaluate(out result, assembler, false);

	/// The value for assignments, which see through symbols defined by assignments.
	public bool EvaluateAsValue(out MCValue result, MCAssembler assembler) => Evaluate(out result, assembler, true);

	/// Folds a - b into addend and clears both if their distance is known.
	static void FoldSymbolDifference(MCAssembler assembler, bool inSet, ref MCSymbol a, ref MCSymbol b, ref int64 addend)
	{
		if ((a == null) || (b == null) || a.IsUndefined || b.IsUndefined)
			return;
		if (!assembler.mWriter.IsSymbolRefDifferenceFullyResolved(a, b, inSet))
			return;
		var fragmentA = a.Fragment;
		var fragmentB = b.Fragment;
		if (fragmentA.mParent != fragmentB.mParent)
			return;
		if (assembler.HasLayout)
		{
			if ((fragmentA == fragmentB) && !a.IsVariable && !b.IsVariable)
				addend += (int64)(a.mOffset - b.mOffset);
			else
				addend += (int64)(assembler.GetSymbolOffset(a) - assembler.GetSymbolOffset(b));
			a = null;
			b = null;
			return;
		}

		// Without a layout the distance is known only if all fragments between the symbols have a fixed size.
		if (a.IsVariable || b.IsVariable)
			return;
		var displacement = (int64)(a.mOffset - b.mOffset);
		let reverse = (fragmentA == fragmentB) ? (a.mOffset < b.mOffset) : (fragmentA.mLayoutOrder < fragmentB.mLayoutOrder);
		if (reverse)
		{
			Swap!(fragmentA, fragmentB);
			displacement = -displacement;
		}
		for (var fragment = fragmentB; fragment != null; fragment = fragment.mNext)
		{
			if (fragment == fragmentA)
			{
				addend += reverse ? -displacement : displacement;
				a = null;
				b = null;
				return;
			}
			if (fragment.mKind == .Data)
				displacement += fragment.mFixedSize;
			else if ((fragment.mKind == .Fill) && fragment.mExpr.EvaluateAsAbsolute(let count))
				displacement += fragment.mFixedSize + count * fragment.mValueSize;
			else
				return;
		}
	}

	/// The sum of two values, false if a relocation cannot express it.
	static bool EvaluateSymbolicAdd(MCAssembler assembler, bool inSet, MCValue lhs, MCValue rhs, ref MCValue result)
	{
		var lhsA = lhs.mAddSym;
		var lhsB = lhs.mSubSym;
		var rhsA = rhs.mAddSym;
		var rhsB = rhs.mSubSym;
		var constant = lhs.mConstant &+ rhs.mConstant;
		if ((assembler != null) && (lhs.mSpecifier == 0) && (rhs.mSpecifier == 0))
		{
			FoldSymbolDifference(assembler, inSet, ref lhsA, ref rhsB, ref constant);
			FoldSymbolDifference(assembler, inSet, ref rhsA, ref lhsB, ref constant);
		}
		if (((lhsA != null) && (rhsA != null)) || ((lhsB != null) && (rhsB != null)))
			return false;
		result = .(lhsA ?? rhsA, lhsB ?? rhsB, constant, (lhs.mSpecifier != 0) ? lhs.mSpecifier : rhs.mSpecifier);
		return true;
	}

	bool Evaluate(out MCValue result, MCAssembler assembler, bool inSet)
	{
		result = default;
		switch (mKind)
		{
		case .Target:
			return (assembler != null) && assembler.HasFinalLayout && ((MCTargetExpr)this).EvaluateTarget(out result, assembler);
		case .Constant:
			result.mConstant = ((MCConstantExpr)this).mValue;
			return true;
		case .SymbolRef:
			let symbolRef = (MCSymbolRefExpr)this;
			let symbol = symbolRef.mSymbol;
			let specifier = symbolRef.mSpecifier;
			if (symbol.mIsResolving)
			{
				if ((assembler != null) && assembler.HasFinalLayout)
				{
					assembler.mContext.ReportError(scope $"cyclic dependency detected for symbol '{symbol.mName}'", symbol.mValue.mLocation);
					symbol.SetVariableValue(MCConstantExpr.Create(0, assembler.mContext));
				}
				return false;
			}
			if (symbol.IsVariable && !symbol.mIsWeakExternal && ((specifier == 0) || ((assembler != null) && assembler.HasLayout)))
			{
				symbol.mIsResolving = true;
				defer { symbol.mIsResolving = false; }
				if (!symbol.mValue.Evaluate(out result, assembler, inSet))
					return false;
				// A symbol relative to a section stays the target of relocations; label differences are constants.
				let a = result.mAddSym;
				if (inSet || !((a != null) && (result.mSubSym == null) && a.IsInSection))
				{
					if (specifier != 0)
					{
						if (result.IsAbsolute)
						{
							result = .(symbol, null, 0, specifier);
							return true;
						}
						if ((result.mSpecifier != 0) || (a == null) || (result.mSubSym != null) || (result.mConstant != 0))
							return false;
						result.mSpecifier = specifier;
					}
					return true;
				}
			}
			result = .(symbol, null, 0, specifier);
			return true;
		case .Register:
			return false;
		case .Unary:
			let unary = (MCUnaryExpr)this;
			if (!unary.mExpr.Evaluate(let value, assembler, inSet))
				return false;
			switch (unary.mOpcode)
			{
			case .LNot:
				if (!value.IsAbsolute)
					return false;
				result = .((value.mConstant == 0) ? 1 : 0);
			case .Minus:
				if ((value.mAddSym != null) && (value.mSubSym == null))
					return false;
				result = .(value.mSubSym, value.mAddSym, 0 &- value.mConstant);
			case .Not:
				if (!value.IsAbsolute)
					return false;
				result = .(~value.mConstant);
			case .Plus:
				result = value;
			}
			return true;
		case .Binary:
			let binary = (MCBinaryExpr)this;
			if ((binary.mLHS.mKind == .Register) && (binary.mRHS.mKind == .Register) && ((binary.mOpcode == .EQ) || (binary.mOpcode == .NE)))
			{
				let isEqual = ((MCRegisterExpr)binary.mLHS).mRegister == ((MCRegisterExpr)binary.mRHS).mRegister;
				result = .((isEqual == (binary.mOpcode == .EQ)) ? -1 : 0);
				return true;
			}
			if (!binary.mLHS.Evaluate(var lhs, assembler, inSet))
				return false;
			if (!binary.mRHS.Evaluate(var rhs, assembler, inSet))
				return false;
			if (!lhs.IsAbsolute || !rhs.IsAbsolute)
			{
				if ((binary.mOpcode != .Add) && (binary.mOpcode != .Sub))
					return false;
				if (binary.mOpcode == .Sub)
				{
					Swap!(rhs.mAddSym, rhs.mSubSym);
					rhs.mConstant = 0 &- rhs.mConstant;
				}
				if (rhs.IsAbsolute)
				{
					lhs.mConstant &+= rhs.mConstant;
					result = lhs;
					return true;
				}
				if (lhs.IsAbsolute)
				{
					rhs.mConstant &+= lhs.mConstant;
					result = rhs;
					return true;
				}
				if ((lhs.mSubSym != null) && (lhs.mSpecifier != 0))
					return false;
				if ((rhs.mSubSym != null) && (rhs.mSpecifier != 0))
					return false;
				return EvaluateSymbolicAdd(assembler, inSet, lhs, rhs, ref result);
			}
			return Fold(binary.mOpcode, lhs.mConstant, rhs.mConstant, out result.mConstant);
		}
	}

	static bool Fold(MCBinaryExpr.Opcode opcode, int64 lhs, int64 rhs, out int64 result)
	{
		result = 0;
		switch (opcode)
		{
		case .Add: result = lhs &+ rhs;
		case .Sub: result = lhs &- rhs;
		case .Mul: result = lhs &* rhs;
		case .Div, .Mod:
			if (rhs == 0)
				return false;
			if (rhs == -1)
				result = (opcode == .Div) ? (0 &- lhs) : 0;
			else
				result = (opcode == .Div) ? (lhs / rhs) : (lhs % rhs);
		case .And: result = lhs & rhs;
		case .Or: result = lhs | rhs;
		case .OrNot: result = lhs | ~rhs;
		case .Xor: result = lhs ^ rhs;
		case .Shl, .AShr, .LShr:
			if ((rhs < 0) || (rhs > 63))
				return false;
			if (opcode == .Shl)
				result = (int64)((uint64)lhs << rhs);
			else
				result = (opcode == .AShr) ? (lhs >> rhs) : (int64)((uint64)lhs >> rhs);
		case .LAnd: result = ((lhs != 0) && (rhs != 0)) ? 1 : 0;
		case .LOr: result = ((lhs != 0) || (rhs != 0)) ? 1 : 0;
		// Comparisons are -1 if true.
		case .EQ: result = (lhs == rhs) ? -1 : 0;
		case .NE: result = (lhs != rhs) ? -1 : 0;
		case .GT: result = (lhs > rhs) ? -1 : 0;
		case .GTE: result = (lhs >= rhs) ? -1 : 0;
		case .LT: result = (lhs < rhs) ? -1 : 0;
		case .LTE: result = (lhs <= rhs) ? -1 : 0;
		}
		return true;
	}

	/// The fragment a symbol equated to this expression is in: null if undefined, MCSymbol.sAbsoluteFragment if absolute.
	public MCFragment FindAssociatedFragment()
	{
		switch (mKind)
		{
		case .Target:
			return ((MCTargetExpr)this).FindTargetFragment();
		case .Constant:
			return MCSymbol.sAbsoluteFragment;
		case .SymbolRef:
			let symbol = ((MCSymbolRefExpr)this).mSymbol;
			if (symbol.mFragment != null)
				return symbol.mFragment;
			if (symbol.mIsResolving)
				return MCSymbol.sAbsoluteFragment;
			symbol.mIsResolving = true;
			let fragment = symbol.Fragment;
			symbol.mIsResolving = false;
			return fragment;
		case .Register:
			return null;
		case .Unary:
			return ((MCUnaryExpr)this).mExpr.FindAssociatedFragment();
		case .Binary:
			let binary = (MCBinaryExpr)this;
			let lhs = binary.mLHS.FindAssociatedFragment();
			let rhs = binary.mRHS.FindAssociatedFragment();
			if (lhs == MCSymbol.sAbsoluteFragment)
				return rhs;
			if (rhs == MCSymbol.sAbsoluteFragment)
				return lhs;
			if (binary.mOpcode == .Sub)
				return MCSymbol.sAbsoluteFragment;
			return lhs ?? rhs;
		}
	}
}

/// A value that only some format of objects has.
abstract class MCTargetExpr : MCExpr
{
	protected this() : base(.Target)
	{
	}

	public abstract void PrintTarget(String strBuffer, MCAsmInfo asmInfo);
	/// Only called when the layout is final.
	public abstract bool EvaluateTarget(out MCValue result, MCAssembler assembler);
	public abstract MCFragment FindTargetFragment();
}

class MCConstantExpr : MCExpr
{
	public readonly int64 mValue;
	/// The number of bytes that text shows in hexadecimal digits, or 0 for a decimal number.
	public readonly uint8 mHexSize;
	/// As mHexSize: hexadecimal without zeros in front.
	public const uint8 cHexWithoutPadding = 0xff;

	this(int64 value, uint8 hexSize) : base(.Constant)
	{
		mValue = value;
		mHexSize = hexSize;
	}

	public static MCConstantExpr Create(int64 value, MCContext context, uint8 hexSize = 0) => new:(context.mAlloc) MCConstantExpr(value, hexSize);
}

class MCSymbolRefExpr : MCExpr
{
	public readonly MCSymbol mSymbol;
	/// Target specific relocation specifier, for x86 one of the X86.S_ constants; 0 for none.
	public readonly uint16 mSpecifier;

	this(MCSymbol symbol, uint16 specifier) : base(.SymbolRef)
	{
		mSymbol = symbol;
		mSpecifier = specifier;
	}

	public static MCSymbolRefExpr Create(MCSymbol symbol, MCContext context, uint16 specifier = 0) =>
		new:(context.mAlloc) MCSymbolRefExpr(symbol, specifier);
}

/// The name of a register, which only the parser of the target can make use of.
class MCRegisterExpr : MCExpr
{
	public readonly MCRegister mRegister;
	public readonly StringView mName;

	this(MCRegister register, StringView name) : base(.Register)
	{
		mRegister = register;
		mName = name;
	}

	public static MCRegisterExpr Create(MCRegister register, MCContext context) =>
		new:(context.mAlloc) MCRegisterExpr(register, context.mRegisterInfo.GetAsmName(register));
}

class MCUnaryExpr : MCExpr
{
	public enum Opcode : uint8
	{
		case LNot, Minus, Not, Plus;
	}

	public readonly Opcode mOpcode;
	public readonly MCExpr mExpr;

	this(Opcode opcode, MCExpr expr) : base(.Unary)
	{
		mOpcode = opcode;
		mExpr = expr;
	}

	public static MCUnaryExpr Create(Opcode opcode, MCExpr expr, MCContext context) => new:(context.mAlloc) MCUnaryExpr(opcode, expr);
}

class MCBinaryExpr : MCExpr
{
	public enum Opcode : uint8
	{
		case Add, And, Div, EQ, GT, GTE, LAnd, LOr, LT, LTE, Mod, Mul, NE, Or, OrNot, Shl, AShr, LShr, Sub, Xor;

		public StringView Text
		{
			get
			{
				switch (this)
				{
				case .Add: return "+";
				case .And: return "&";
				case .Div: return "/";
				case .EQ: return "==";
				case .GT: return ">";
				case .GTE: return ">=";
				case .LAnd: return "&&";
				case .LOr: return "||";
				case .LT: return "<";
				case .LTE: return "<=";
				case .Mod: return "%";
				case .Mul: return "*";
				case .NE: return "!=";
				case .Or: return "|";
				case .OrNot: return "!";
				case .Shl: return "<<";
				case .AShr, .LShr: return ">>";
				case .Sub: return "-";
				case .Xor: return "^";
				}
			}
		}
	}

	public readonly Opcode mOpcode;
	public readonly MCExpr mLHS;
	public readonly MCExpr mRHS;

	this(Opcode opcode, MCExpr lhs, MCExpr rhs) : base(.Binary)
	{
		mOpcode = opcode;
		mLHS = lhs;
		mRHS = rhs;
	}

	public static MCBinaryExpr Create(Opcode opcode, MCExpr lhs, MCExpr rhs, MCContext context) =>
		new:(context.mAlloc) MCBinaryExpr(opcode, lhs, rhs);
	public static MCBinaryExpr CreateAdd(MCExpr lhs, MCExpr rhs, MCContext context) => Create(.Add, lhs, rhs, context);
	public static MCBinaryExpr CreateSub(MCExpr lhs, MCExpr rhs, MCContext context) => Create(.Sub, lhs, rhs, context);
	/// The distance hi - lo.
	public static MCBinaryExpr CreateSub(MCSymbol hi, MCSymbol lo, MCContext context) =>
		CreateSub(MCSymbolRefExpr.Create(hi, context), MCSymbolRefExpr.Create(lo, context), context);
}
