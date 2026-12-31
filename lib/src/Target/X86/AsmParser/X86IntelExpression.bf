// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of IntelExprStateMachine and InfixCalculator in llvm/lib/Target/X86/AsmParser/X86AsmParser.cpp
using System;
using System.Collections;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Collects the tokens of an operand in Intel syntax, such as [rax + 4*rcx - 8]. Registers count as 0 in the calculation.
/// Methods return a message if the token cannot be there.
class X86IntelExpression
{
	public enum Operator : uint8
	{
		case Or, Xor, And, LShift, RShift, Plus, Minus, Multiply, Divide, Mod, Not, Neg, RParen, LParen;

		public int Precedence
		{
			get
			{
				switch (this)
				{
				case .Or: return 0;
				case .Xor: return 1;
				case .And: return 2;
				case .LShift, .RShift: return 4;
				case .Plus, .Minus: return 5;
				case .Multiply, .Divide, .Mod: return 6;
				case .Not: return 7;
				case .Neg: return 8;
				case .RParen: return 9;
				case .LParen: return 10;
				}
			}
		}
	}

	/// The last token.
	enum State : uint8
	{
		case Init, Binary, Plus, Minus, Not, Multiply, Offset, LBrac, RBrac, LParen, RParen, Register, Integer;

		/// Whether a value has to follow.
		public bool NeedsValue
		{
			get
			{
				switch (this)
				{
				case .Init, .Binary, .Plus, .Minus, .Not, .Multiply, .LBrac, .LParen: return true;
				default: return false;
				}
			}
		}
	}

	enum Item
	{
		case Number(int64 value);
		case Register;
		case Operation(Operator op);
	}

	public const StringView cUnknownToken = "unknown token in expression";
	const StringView cRegistersUsed = "BaseReg/IndexReg already set!";

	State mState = .Init;
	State mPrevState = .Init;
	public MCRegister mBaseReg;
	public MCRegister mIndexReg;
	/// 0 if none was written.
	public int64 mScale;
	public MCExpr mSymbol;
	public bool mIsMemory;
	public bool mHasBrackets;
	public bool mHasOffsetOperator;
	MCRegister mLastReg;
	int64 mOffset;
	bool mIsInBrackets;
	/// Shunting-yard algorithm.
	List<Operator> mOperators = new .() ~ delete _;
	List<Item> mPostfix = new .() ~ delete _;

	public bool IsComplete => (mState == .RBrac) || (mState == .RParen) || (mState == .Integer) || (mState == .Register) || (mState == .Offset);

	void Enter(State state)
	{
		mPrevState = mState;
		mState = state;
	}

	void Push(Operator op)
	{
		// Push the new operator if it has a higher precedence than the operator on the top of the stack or the operator on the top of the stack is a left
		// parentheses.
		if (!mOperators.IsEmpty && (op.Precedence <= mOperators.Back.Precedence) && (mOperators.Back != .LParen))
		{
			// The operator on the top of the stack has higher precedence than the new operator.
			int depth = 0;
			while (!mOperators.IsEmpty)
			{
				let top = mOperators.Back;
				if ((top.Precedence < op.Precedence) && (depth == 0))
					break;
				// If we have an even parentheses count and we see a left parentheses, then stop processing.
				if ((depth == 0) && (top == .LParen))
					break;
				mOperators.PopBack();
				if (top == .RParen)
					depth++;
				else if (top == .LParen)
					depth--;
				else
					mPostfix.Add(.Operation(top));
			}
		}
		mOperators.Add(op);
	}

	/// The sum of all numbers. Returns a message if it cannot be calculated.
	public StringView Evaluate(out int64 result)
	{
		result = 0;
		while (!mOperators.IsEmpty)
		{
			let op = mOperators.PopBack();
			if ((op != .LParen) && (op != .RParen))
				mPostfix.Add(.Operation(op));
		}
		if (mPostfix.IsEmpty)
		{
			result = mOffset;
			return default;
		}

		// Upstream asserts instead of the following messages.
		let stack = scope List<(int64 value, bool isRegister)>();
		for (let item in mPostfix)
		{
			switch (item)
			{
			case .Number(let value): stack.Add((value, false));
			case .Register: stack.Add((0, true));
			case .Operation(let op):
				if (stack.IsEmpty)
					return cUnknownToken;
				let b = stack.PopBack();
				if ((op != .Plus) && (op != .Minus) && b.isRegister)
					return "a register can only be added in an expression";
				if ((op == .Neg) || (op == .Not))
				{
					stack.Add(((op == .Neg) ? (0 &- b.value) : ~b.value, false));
					break;
				}
				if (stack.IsEmpty)
					return cUnknownToken;
				let a = stack.PopBack();
				if ((op != .Plus) && (op != .Minus) && a.isRegister)
					return "a register can only be added in an expression";
				int64 value = 0;
				switch (op)
				{
				case .Or: value = a.value | b.value;
				case .Xor: value = a.value ^ b.value;
				case .And: value = a.value & b.value;
				case .LShift, .RShift:
					if ((b.value < 0) || (b.value > 63))
						return "shift amount out of range";
					value = (op == .LShift) ? (a.value << (int)b.value) : (a.value >> (int)b.value);
				case .Plus: value = a.value &+ b.value;
				case .Minus: value = a.value &- b.value;
				case .Multiply: value = a.value &* b.value;
				case .Divide, .Mod:
					if (b.value == 0)
						return "division by zero";
					if (b.value == -1)
						value = (op == .Divide) ? (0 &- a.value) : 0;
					else
						value = (op == .Divide) ? (a.value / b.value) : (a.value % b.value);
				default: Runtime.FatalError("unexpected operator");
				}
				stack.Add((value, false));
			}
		}
		if (stack.Count != 1)
			return cUnknownToken;
		result = stack[0].value &+ mOffset;
		return default;
	}

	/// After a token that ends a term.
	StringView UseLastRegister()
	{
		if ((mState != .Register) || (mPrevState == .Multiply))
			return default;
		// If we already have a BaseReg, then assume this is the IndexReg with no explicit scale.
		if (mBaseReg == 0)
			mBaseReg = mLastReg;
		else
		{
			if (mIndexReg != 0)
				return cRegistersUsed;
			mIndexReg = mLastReg;
			mScale = 0;
		}
		return default;
	}

	StringView SetScale(MCRegister index, int64 scale)
	{
		if (mIndexReg != 0)
			return cRegistersUsed;
		mIndexReg = index;
		mScale = (.)(uint32)scale;
		return ((mScale == 1) || (mScale == 2) || (mScale == 4) || (mScale == 8)) ? default : "scale factor in address must be 1, 2, 4 or 8";
	}

	/// All binary operators but plus and minus.
	public StringView OnBinary(Operator op)
	{
		let takesRegister = (op != .Divide) && (op != .Mod);
		if ((mState != .Integer) && (mState != .RParen) && !(takesRegister && (mState == .Register)))
			return cUnknownToken;
		Enter((op == .Multiply) ? .Multiply : .Binary);
		Push(op);
		return default;
	}

	public StringView OnPlus()
	{
		if ((mState != .Integer) && (mState != .RParen) && (mState != .Register) && (mState != .Offset))
			return cUnknownToken;
		let message = UseLastRegister();
		Push(.Plus);
		Enter(.Plus);
		return message;
	}

	public StringView OnMinus()
	{
		// push minus operator if it is not a negate operator
		StringView message = default;
		if ((mState == .Register) || (mState == .RParen) || (mState == .Integer) || (mState == .RBrac) || (mState == .Offset))
		{
			message = UseLastRegister();
			Push(.Minus);
		}
		// We have negate operator for Scale: it's illegal
		else if ((mPrevState == .Register) && (mState == .Multiply))
			return "Scale can't be negative";
		else if (mState == .Minus)
			return cUnknownToken;
		else
			Push(.Neg);
		Enter(.Minus);
		return message;
	}

	public StringView OnNot()
	{
		if (!mState.NeedsValue)
			return cUnknownToken;
		Push(.Not);
		Enter(.Not);
		return default;
	}

	public StringView OnRegister(MCRegister register)
	{
		switch (mState)
		{
		case .Plus, .LParen, .LBrac:
			mLastReg = register;
			mPostfix.Add(.Register);
		case .Multiply:
			// Index Register - Scale * Register
			if (mPrevState != .Integer)
				return cUnknownToken;
			// Get the scale and replace the 'Scale * Register' with '0'.
			let scale = mPostfix.PopBack();
			int64 value = -1;
			if (scale case .Number(let number))
				value = number;
			let message = SetScale(register, value);
			if (!message.IsEmpty)
				return message;
			mPostfix.Add(.Number(0));
			mOperators.PopBack();
		default:
			return cUnknownToken;
		}
		Enter(.Register);
		return default;
	}

	public StringView OnInteger(int64 value)
	{
		if (!mState.NeedsValue)
			return cUnknownToken;
		if ((mPrevState == .Register) && (mState == .Multiply))
		{
			// Index Register - Register * Scale
			let message = SetScale(mLastReg, value);
			if (!message.IsEmpty)
				return message;
			// Get the scale and replace the 'Register * Scale' with '0'.
			mOperators.PopBack();
		}
		else
			mPostfix.Add(.Number(value));
		Enter(.Integer);
		return default;
	}

	StringView SetSymbol(MCExpr symbol)
	{
		if (mSymbol != null)
			return "cannot use more than one symbol in memory operand";
		mSymbol = symbol;
		mPostfix.Add(.Number(0));
		return default;
	}

	public StringView OnIdentifier(MCExpr expr)
	{
		// Treat a symbolic constant like an integer
		if (let constant = expr as MCConstantExpr)
			return OnInteger(constant.mValue);
		switch (mState)
		{
		case .Plus, .Minus, .Not, .Init, .LBrac, .LParen:
		default: return cUnknownToken;
		}
		// Upstream drops the minus of a - b, and the complement.
		if ((mState == .Minus) || (mState == .Not))
			return "a symbol can only be added in an expression";
		let message = SetSymbol(expr);
		mIsMemory = true;
		Enter(.Integer);
		return message;
	}

	public StringView OnOffset(MCExpr expr)
	{
		if ((mState != .Plus) && (mState != .Init) && (mState != .LBrac))
			return "unexpected offset operator expression";
		// As we cannot yet resolve the actual value (offset), we retain the requested semantics by pushing a '0' to the operands stack
		let message = SetSymbol(expr);
		mHasOffsetOperator = true;
		Enter(.Offset);
		return message;
	}

	/// A number after a dot, as in [rax].8
	public void AddOffset(int64 offset) => mOffset &+= offset;

	public StringView OnLBrac()
	{
		if (mIsInBrackets)
			return "unexpected bracket encountered";
		switch (mState)
		{
		case .RBrac, .Integer, .RParen:
			Enter(.Plus);
			Push(.Plus);
		case .Init:
			Enter(.LBrac);
		default:
			return cUnknownToken;
		}
		mIsMemory = true;
		mHasBrackets = true;
		mIsInBrackets = true;
		return default;
	}

	public StringView OnRBrac()
	{
		if ((mState != .Integer) && (mState != .Offset) && (mState != .Register) && (mState != .RParen))
			return cUnknownToken;
		if (!mIsInBrackets)
			return "unexpected bracket encountered";
		mIsInBrackets = false;
		let message = UseLastRegister();
		Enter(.RBrac);
		return message;
	}

	public StringView OnLParen()
	{
		if (!mState.NeedsValue)
			return cUnknownToken;
		Push(.LParen);
		Enter(.LParen);
		return default;
	}

	public StringView OnRParen()
	{
		if ((mState != .Integer) && (mState != .Offset) && (mState != .Register) && (mState != .RBrac) && (mState != .RParen))
			return cUnknownToken;
		// In the case of a multiply, onRegister has already set IndexReg directly, with appropriate scale.
		let message = UseLastRegister();
		Push(.RParen);
		Enter(.RParen);
		return message;
	}
}
