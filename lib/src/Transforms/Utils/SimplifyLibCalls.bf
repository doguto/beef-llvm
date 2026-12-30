// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/SimplifyLibCalls.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.TargetParser;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Utils.BuildLibCalls;

namespace BeefLLVM.Transforms.Utils;

/// The parts that both simplifiers use.
class LibCallHelpers
{
	// Helper Functions
	protected static bool IgnoreCallingConv(LibFunc func)
	{
		return (func == .Abs) || (func == .Labs) || (func == .Llabs) || (func == .Strlen);
	}

	/// Return true if it is only used in equality comparisons with With.
	protected static bool IsOnlyUsedInEqualityComparison(Value v, Value with)
	{
		for (let u in v.Users)
		{
			if (let ic = AsICmpInst(u))
			{
				if (ic.mPredicate.IsEquality && (ic.GetOperand(1) == with))
					continue;
			}
			// Unknown instruction.
			return false;
		}
		return true;
	}

	protected static bool CallHasFloatingPointArgument(CallBase ci)
	{
		for (let arg in ci.Args)
		{
			if (arg.mType.IsFloatingPoint)
				return true;
		}
		return false;
	}

	protected static bool CallHasFP128Argument(CallBase ci)
	{
		for (let arg in ci.Args)
		{
			if (arg.mType.mKind == .FP128)
				return true;
		}
		return false;
	}

	// Convert the entire string Str representing an integer in Base, up to
	// the terminating nul if present, to a constant according to the rules
	// of strtoul[l] or, when AsSigned is set, of strtol[l].  On success
	// return the result, otherwise null.
	// The function assumes the string is encoded in ASCII and carefully
	// avoids converting sequences (including "") that the corresponding
	// library call might fail and set errno for.
	protected static uint64 Mask(int bits) => (bits >= 64) ? uint64.MaxValue : (((uint64)1 << bits) - 1);

	protected static bool IsSpace(char8 c) => (c == ' ') || ((c >= '\t') && (c <= '\r'));

	protected static Value ConvertStrToInt(CallBase ci, StringView source, Value endPtr, uint64 baseValue, bool asSigned, FoldingBuilder b)
	{
		var str = source;
		var baseValue;
		if ((baseValue < 2) || (baseValue > 36))
		{
			if (baseValue != 0)
			{
				// Fail for an invalid base (required by POSIX).
				return null;
			}
		}

		// Current offset into the original string to reflect in EndPtr.
		int offset = 0;
		// Strip leading whitespace.
		for (; offset != str.Length; offset++)
		{
			if (!IsSpace(str[offset]))
			{
				str = str.Substring(offset);
				break;
			}
		}

		if (str.IsEmpty)
		{
			// Fail for empty subject sequences (POSIX allows but doesn't require
			// strtol[l]/strtoul[l] to fail with EINVAL).
			return null;
		}

		// Strip but remember the sign.
		bool negate = str[0] == '-';
		if ((str[0] == '-') || (str[0] == '+'))
		{
			str = str.Substring(1);
			if (str.IsEmpty)
			{
				// Fail for a sign with nothing after it.
				return null;
			}
			++offset;
		}

		// Set Max to the absolute value of the minimum (for signed), or
		// to the maximum (for unsigned) value representable in the type.
		let retTy = ci.mType;
		int nBits = retTy.BitWidth;
		uint64 max = asSigned ? Mask(nBits - 1) + (negate ? 1 : 0) : Mask(nBits);

		// Autodetect Base if it's zero and consume the "0x" prefix.
		if (str.Length > 1)
		{
			if (str[0] == '0')
			{
				if (str[1].ToUpper == 'X')
				{
					if ((str.Length == 2) || ((baseValue != 0) && (baseValue != 16)))
					{
						// Fail if Base doesn't allow the "0x" prefix or for the prefix
						// alone that implementations like BSD set errno to EINVAL for.
						return null;
					}

					str = str.Substring(2);
					offset += 2;
					baseValue = 16;
				}
				else if (baseValue == 0)
					baseValue = 8;
			}
			else if (baseValue == 0)
				baseValue = 10;
		}
		else if (baseValue == 0)
			baseValue = 10;

		// Convert the rest of the subject sequence, not including the sign,
		// to its uint64_t representation (this assumes the source character
		// set is ASCII).
		uint64 result = 0;
		for (int i = 0; i != str.Length; i++)
		{
			let c = str[i].ToUpper;
			uint64 digVal;
			if (c.IsDigit)
				digVal = (.)(c - '0');
			else if ((c >= 'A') && (c <= 'Z'))
				digVal = (.)(c - 'A') + 10;
			else
				return null;

			if (digVal >= baseValue)
			{
				// Fail if the digit is not valid in the Base.
				return null;
			}

			// Add the digit and fail if the result is not representable in
			// the (unsigned form of the) destination type.
			if ((digVal > max) || (result > (max - digVal) / baseValue))
				return null;
			result = result * baseValue + digVal;
		}

		if (endPtr != null)
		{
			// Store the pointer to the end.
			let off = b.GetInt64((uint64)(offset + str.Length));
			let strBeg = ci.GetOperand(0);
			let strEnd = b.CreateInBoundsGEP(b.mContext.Int8Type, strBeg, scope Value[](off), "endptr");
			b.CreateStore(strEnd, endPtr);
		}

		if (negate)
		{
			// Unsigned negation doesn't overflow.
			result = 0 &- result;
			// For unsigned numbers, discard sign bits.
			if (!asSigned)
				result &= Mask(nBits);
		}

		return b.mContext.GetInt(retTy, result);
	}

	protected static bool IsOnlyUsedInComparisonWithZero(Value v)
	{
		for (let u in v.Users)
		{
			if (let ic = AsICmpInst(u))
			{
				if (let c = ic.GetOperand(1) as Constant)
				{
					if (c.IsNullValue)
						continue;
				}
			}
			// Unknown instruction.
			return false;
		}
		return true;
	}

	protected static bool CanTransformToMemCmp(CallBase ci, Value str, uint64 len, DataLayout dl)
	{
		if (!IsOnlyUsedInComparisonWithZero(ci))
			return false;

		if (!Loads.IsDereferenceableAndAligned(str, 1, APInt(64, len), dl))
			return false;

		if (ci.Func.HasFnAttribute(.SanitizeMemory))
			return false;

		return true;
	}

	protected static void AnnotateDereferenceableBytes(CallBase ci, int argNo, uint64 dereferenceableBytes)
	{
		let f = ci.Func;
		if (f == null)
			return;
		uint64 derefBytes = dereferenceableBytes;
		let addressSpace = ci.GetOperand(argNo).mType.AddressSpace;
		let isNonNull = !IRFunction.IsNullPointerDefined(f, addressSpace) || ci.ParamHasAttr(argNo, .NonNull);
		if (isNonNull)
			derefBytes = Math.Max(ci.mAttributes.GetParam(argNo)?.Get(.DereferenceableOrNull)?.mInt ?? 0, dereferenceableBytes);

		if ((ci.mAttributes.GetParam(argNo)?.Get(.Dereferenceable)?.mInt ?? 0) < derefBytes)
		{
			ci.RemoveParamAttr(argNo, .Dereferenceable);
			if (isNonNull)
				ci.RemoveParamAttr(argNo, .DereferenceableOrNull);
			ci.AddParamAttr(argNo, .Dereferenceable, derefBytes);
		}
	}

	protected static void AnnotateNonNullNoUndefBasedOnAccess(CallBase ci, params Span<int> argNos)
	{
		let f = ci.Func;
		if (f == null)
			return;

		for (let argNo in argNos)
		{
			if (!ci.ParamHasAttr(argNo, .NoUndef))
				ci.AddParamAttr(argNo, .NoUndef);

			if (!ci.ParamHasAttr(argNo, .NonNull))
			{
				if (IRFunction.IsNullPointerDefined(f, ci.GetOperand(argNo).mType.AddressSpace))
					continue;
				ci.AddParamAttr(argNo, .NonNull);
			}

			AnnotateDereferenceableBytes(ci, argNo, 1);
		}
	}

	protected static void AnnotateNonNullAndDereferenceable(CallBase ci, Value size, DataLayout dl, params Span<int> argNos)
	{
		if (let lenC = size as ConstantInt)
		{
			AnnotateNonNullNoUndefBasedOnAccess(ci, params argNos);
			for (let argNo in argNos)
				AnnotateDereferenceableBytes(ci, argNo, lenC.ZExtValue);
		}
		else if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(dl)))
		{
			AnnotateNonNullNoUndefBasedOnAccess(ci, params argNos);
			uint64 x = 0;
			uint64 y = 0;
			if (Match(size, m_Select(m_Value(), m_ConstantInt(ref x), m_ConstantInt(ref y))))
			{
				for (let argNo in argNos)
					AnnotateDereferenceableBytes(ci, argNo, Math.Min(x, y));
			}
		}
	}

	// Copy CallInst "flags" like musttail, notail, and tail. Return New param for
	// easier chaining. Calls to emit* and B.createCall should probably be wrapped
	// in this function when New is created to replace Old. Callers should take
	// care to check Old.isMustTailCall() if they aren't replacing Old directly
	// with New.
	protected static Value CopyFlags(CallBase old, Value new_)
	{
		if (let newCI = AsCallInst(new_))
			newCI.mTailKind = old.mTailKind;
		return new_;
	}

	protected static AttributeSet Merge(AttributeSet a, AttributeSet b, Context context)
	{
		if ((a == null) || (b == null))
			return a ?? b;
		let builder = scope AttrBuilder();
		builder.AddAll(a);
		builder.AddAll(b);
		return builder.Build(context);
	}

	protected static Value MergeAttributesAndFlags(CallBase newCI, CallBase old)
	{
		let context = newCI.Context;
		let from = old.mAttributes, to = newCI.mAttributes;
		// Attributes that do not fit the type of a value are dropped again, e.g. of a result that is void now.
		to.mFn = Merge(to.mFn, from.mFn, context);
		to.mRet = Verifier.WithoutTypeIncompatible(Merge(to.mRet, from.mRet, context), newCI.mType, true, context);
		for (int i < newCI.mNumArgs)
			to.SetParam(i, Verifier.WithoutTypeIncompatible(Merge(to.GetParam(i), from.GetParam(i), context), newCI.GetOperand(i).mType, true, context));

		return CopyFlags(old, newCI);
	}

	/// Compares as unsigned characters, and gives -1, 0 or 1.
	protected static int Compare(StringView a, StringView b)
	{
		for (int i < Math.Min(a.Length, b.Length))
		{
			if (a[i] != b[i])
				return ((uint8)a[i] < (uint8)b[i]) ? -1 : 1;
		}
		return a.Length <=> b.Length;
	}

	protected static int Find(StringView str, uint64 c) => str.IndexOf((char8)(uint8)c);

	/// The first character from an index on that is one of the set or not, or -1.
	protected static int FindFirst(StringView str, StringView set, bool isInSet, int from = 0)
	{
		for (int i = from; i < str.Length; i++)
		{
			if (set.Contains(str[i]) == isInSet)
				return i;
		}
		return -1;
	}

	/// Splits the offset of a GEP into a constant and multiples of variables. Port of GEPOperator::collectOffset.
	protected static bool CollectOffset(User gep, DataLayout dl, int bitWidth, List<(Value mValue, APInt mScale)> variables, ref APInt constant)
	{
		var gti = GepTypes.GepTypeBegin(gep);
		for (let end = GepTypes.GepTypeEnd(gep); gti != end; gti++)
		{
			let index = gti.Operand;
			let isScalable = gti.IndexedType.IsScalable;
			if (let number = index as ConstantInt)
			{
				if (number.mValue.IsZero)
					continue;
				if (isScalable)
					return false;
				constant += (gti.StructTypeOrNull != null) ? APInt(bitWidth, dl.GetStructLayout(gti.StructType).mOffsets[(int)number.ZExtValue]) :
					number.mValue.SExtOrTrunc(bitWidth) * APInt(bitWidth, gti.GetSequentialElementStride(dl));
				continue;
			}
			if ((gti.StructTypeOrNull != null) || isScalable)
				return false;
			let stride = APInt(bitWidth, gti.GetSequentialElementStride(dl));
			let known = variables.FindIndex(scope (entry) => entry.mValue == index);
			if (known >= 0)
				variables[known].mScale += stride;
			else
				variables.Add((index, stride));
		}
		return true;
	}

	protected static Constant GetAsSizeT(TargetLibraryInfo tli, uint64 value, Module m) => m.mContext.GetInt(m.mContext.GetInt(tli.GetSizeTSize(m)), value);

	// Helper to avoid truncating the length if size_t is 32-bits.
	protected static StringView Substr(StringView str, uint64 len)
	{
		return (len >= (uint64)str.Length) ? str : str.Substring(0, (int)len);
	}

	// Helper to transform memchr(S, C, N) == S to N && *S == C and, when
	// NBytes is null, strchr(S, C) to *S == C.  A precondition of the function
	// is that either S is dereferenceable or the value of N is nonzero.
	protected static Value MemChrToCharCompare(CallBase ci, Value nBytes, FoldingBuilder b, DataLayout dl)
	{
		let src = ci.GetOperand(0);
		var charVal = ci.GetOperand(1);

		// Fold memchr(A, C, N) == A to N && *A == C.
		let charTy = b.mContext.Int8Type;
		let char0 = b.CreateLoad(charTy, src);
		charVal = b.CreateTrunc(charVal, charTy);
		var cmp = b.CreateICmpEQ(char0, charVal, "char0cmp");

		if (nBytes != null)
		{
			let zero = ConstantInt.Get(nBytes.mType, 0);
			let and = b.CreateICmpNE(nBytes, zero);
			cmp = b.CreateLogicalAnd(and, cmp);
		}

		let nullPtr = Constant.NullValue(ci.mType);
		return b.CreateSelect(cmp, src, nullPtr);
	}

	// Optimize a memcmp or, when StrNCmp is true, strncmp call CI with constant
	// arrays LHS and RHS and nonconstant Size.
	protected static Value OptimizeMemCmpVarSize(CallBase ci, Value lhs, Value rhs, Value size, bool strNCmp, FoldingBuilder b, DataLayout dl)
	{
		if (lhs == rhs)
		{
			// memcmp(s,s,x) -> 0
			return Constant.NullValue(ci.mType);
		}

		StringView lStr = .();
		StringView rStr = .();
		if (!ValueTracking.GetConstantStringInfo(lhs, ref lStr, false) || !ValueTracking.GetConstantStringInfo(rhs, ref rStr, false))
			return null;

		// If the contents of both constant arrays are known, fold a call to
		// memcmp(A, B, N) to
		//   N <= Pos ? 0 : (A < B ? -1 : B < A ? +1 : 0)
		// where Pos is the first mismatch between A and B, determined below.
		int pos = 0;
		let zero = ConstantInt.Get(ci.mType, 0);
		for (int minSize = Math.Min(lStr.Length, rStr.Length); ; pos++)
		{
			if ((pos == minSize) || (strNCmp && ((lStr[pos] == '\0') && (rStr[pos] == '\0'))))
			{
				// One array is a leading part of the other of equal or greater
				// size, or for strncmp, the arrays are equal strings.
				// Fold the result to zero.  Size is assumed to be in bounds, since
				// otherwise the call would be undefined.
				return zero;
			}

			if (lStr[pos] != rStr[pos])
				break;
		}

		// Normalize the result.
		int iRes = ((uint8)lStr[pos] < (uint8)rStr[pos]) ? -1 : 1;
		let maxSize = ConstantInt.Get(size.mType, (uint64)pos);
		let cmp = b.CreateICmp(.IULE, size, maxSize);
		let res = ConstantInt.GetSigned(ci.mType, iRes);
		return b.CreateSelect(cmp, zero, res);
	}

	// Optimize a memcmp call CI with constant size Len.
	protected static Value OptimizeMemCmpConstantSize(CallBase ci, Value lhs, Value rhs, uint64 len, FoldingBuilder b, DataLayout dl)
	{
		if (len == 0)
		{
			// memcmp(s1,s2,0) -> 0
			return Constant.NullValue(ci.mType);
		}

		// memcmp(S1,S2,1) -> *(unsigned char*)LHS - *(unsigned char*)RHS
		if (len == 1)
		{
			let lhsv = b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, lhs, "lhsc"), ci.mType, "lhsv");
			let rhsv = b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, rhs, "rhsc"), ci.mType, "rhsv");
			return b.CreateSub(lhsv, rhsv, "chardiff");
		}

		// memcmp(S1,S2,N/8)==0 -> (*(intN_t*)S1 != *(intN_t*)S2)==0
		// TODO: The case where both inputs are constants does not need to be limited
		// to legal integers or equality comparison. See block below this.
		if ((len <= 64) && dl.IsLegalInteger((int)len * 8) && ValueTracking.IsOnlyUsedInZeroEqualityComparison(ci))
		{
			let intType = ci.Context.GetInt((int)(len * 8));
			let prefAlignment = dl.PreferredAlign(intType);

			// First, see if we can fold either argument to a constant.
			Value lhsv = null;
			if (let lhsc = lhs as Constant)
				lhsv = ConstantFolding.ConstantFoldLoadFromConstPtr(lhsc, intType, dl);

			Value rhsv = null;
			if (let rhsc = rhs as Constant)
				rhsv = ConstantFolding.ConstantFoldLoadFromConstPtr(rhsc, intType, dl);

			// Don't generate unaligned loads. If either source is constant data,
			// alignment doesn't matter for that source because there is no load.
			if (((lhsv != null) || (Local.GetKnownAlignment(lhs, dl, ci) >= prefAlignment)) &&
				((rhsv != null) || (Local.GetKnownAlignment(rhs, dl, ci) >= prefAlignment)))
			{
				if (lhsv == null)
					lhsv = b.CreateLoad(intType, lhs, "lhsv");
				if (rhsv == null)
					rhsv = b.CreateLoad(intType, rhs, "rhsv");
				return b.CreateZExt(b.CreateICmpNE(lhsv, rhsv), ci.mType, "memcmp");
			}
		}

		return null;
	}

	// Math Library Optimizations
	// Replace a libcall CI with a call to intrinsic IID
	protected static Value ReplaceUnaryCall(CallBase ci, FoldingBuilder b, IntrinsicID iid)
	{
		let newCall = b.CreateUnaryIntrinsic(iid, ci.GetOperand(0), ci);
		newCall.TakeName(ci);
		return CopyFlags(ci, newCall);
	}

	/// Return a variant of Val with float type.
	/// Currently this works in two cases: If Val is an FPExtension of a float
	/// value to something bigger, simply return the operand.
	/// If Val is a ConstantFP but can be converted to a float ConstantFP without
	/// loss of precision do so.
	protected static Value ValueHasFloatPrecision(Value val)
	{
		if (let cast = AsFPExtInst(val))
		{
			let op = cast.GetOperand(0);
			if (op.mType.mKind == .Float)
				return op;
		}
		if (let imm = val as ConstantFP)
		{
			let f = imm.mValue.Convert(.Single);
			// A NaN keeps its payload only when nothing of it is cut off.
			if (f.Convert(imm.mValue.mKind) == imm.mValue)
				return ConstantFP.Get(imm.Context.FloatType, f);
		}
		return null;
	}

	/// Shrink double -> float functions.
	protected static Value OptimizeDoubleFP(CallBase ci, FoldingBuilder b, bool isBinary, TargetLibraryInfo tli, bool isPrecise = false)
	{
		let calleeFn = ci.CalledFunction;
		if ((ci.mType.mKind != .Double) || (calleeFn == null))
			return null;

		// If not all the uses of the function are converted to float, then bail out.
		// This matters if the precision of the result is more important than the
		// precision of the arguments.
		if (isPrecise)
		{
			for (let u in ci.Users)
			{
				let cast = AsFPTruncInst(u);
				if ((cast == null) || (cast.mType.mKind != .Float))
					return null;
			}
		}

		// If this is something like 'g((double) float)', convert to 'gf(float)'.
		Value[2] v;
		v[0] = ValueHasFloatPrecision(ci.GetOperand(0));
		v[1] = isBinary ? ValueHasFloatPrecision(ci.GetOperand(1)) : null;
		if ((v[0] == null) || (isBinary && (v[1] == null)))
			return null;

		// If call isn't an intrinsic, check that it isn't within a function with the
		// same name as the float version of this call, otherwise the result is an
		// infinite loop.  For example, from MinGW-w64:
		//
		// float expf(float val) { return (float) exp((double) val); }
		let calleeName = calleeFn.Name;
		bool isIntrinsic = calleeFn.IsIntrinsic;
		if (!isIntrinsic)
		{
			let callerName = ci.Func.Name;
			if (callerName.EndsWith('f') && (callerName.Length == (calleeName.Length + 1)) && callerName.StartsWith(calleeName))
				return null;
		}

		// Propagate the math semantics from the current function to the new function.
		let guard = scope FastMathFlagGuard(b);
		b.mFastMath = ci.FastMathFlags.mFlags;

		// g((double) float) -> (double) gf(float)
		Value r = null;
		if (isIntrinsic)
		{
			IntrinsicID iid = calleeFn.IntrinsicID;
			r = isBinary ? b.CreateIntrinsic(iid, scope IRType[](b.mContext.FloatType), scope Value[](v[0], v[1])) :
				b.CreateIntrinsic(iid, scope IRType[](b.mContext.FloatType), scope Value[](v[0]));
		}
		else
		{
			let calleeAttrs = calleeFn.mAttributes;
			r = isBinary ? EmitBinaryFloatFnCall(v[0], v[1], tli, calleeName, b, calleeAttrs) :
				EmitUnaryFloatFnCall(v[0], tli, calleeName, b, calleeAttrs);
		}
		return b.CreateFPExt(r, b.mContext.DoubleType);
	}

	/// Shrink double -> float for unary functions.
	protected static Value OptimizeUnaryDoubleFP(CallBase ci, FoldingBuilder b, TargetLibraryInfo tli, bool isPrecise = false)
	{
		return OptimizeDoubleFP(ci, b, false, tli, isPrecise);
	}

	/// Shrink double -> float for binary functions.
	protected static Value OptimizeBinaryDoubleFP(CallBase ci, FoldingBuilder b, TargetLibraryInfo tli, bool isPrecise = false)
	{
		return OptimizeDoubleFP(ci, b, true, tli, isPrecise);
	}

	// Return a properly extended integer (DstWidth bits wide) if the operation is
	// an itofp.
	protected static Value GetIntToFPVal(Value i2F, FoldingBuilder b, int dstWidth)
	{
		if (IsSIToFPInst(i2F) || IsUIToFPInst(i2F))
		{
			let op = ((Instruction)i2F).GetOperand(0);
			// Make sure that the exponent fits inside an "int" of size DstWidth,
			// thus avoiding any range issues that FP has not.
			int bitWidth = op.mType.ScalarSizeInBits;
			if ((bitWidth < dstWidth) || ((bitWidth == dstWidth) && IsSIToFPInst(i2F)))
			{
				let intTy = op.mType.WithNewBitWidth(dstWidth);
				return IsSIToFPInst(i2F) ? b.CreateSExt(op, intTy) : b.CreateZExt(op, intTy);
			}
		}

		return null;
	}

	protected static Value GetSqrtCall(Value v, AttributeList attrs, bool noErrno, Module m, FoldingBuilder b, TargetLibraryInfo tli)
	{
		// If errno is never set, then use the intrinsic for sqrt().
		if (noErrno)
			return b.CreateUnaryIntrinsic(.Sqrt, v, .(), "sqrt");

		// Otherwise, use the libcall for sqrt().
		if (HasFloatFn(m, tli, v.mType, .Sqrt, .Sqrtf, .Sqrtl))
		{
			// TODO: We also should check that the target can in fact lower the sqrt()
			// libcall. We currently have no way to ask this question, so we ask if
			// the target has a sqrt() libcall, which is not exactly the same.
			return EmitUnaryFloatFnCall(v, tli, .Sqrt, .Sqrtf, .Sqrtl, b, attrs);
		}

		return null;
	}

	protected static Value CreatePowWithIntegerExponent(Value baseValue, Value expo, Module m, FoldingBuilder b)
	{
		return b.CreateIntrinsic(.Powi, scope IRType[](baseValue.mType, expo.mType), scope Value[](baseValue, expo));
	}

	protected static bool IsTrigLibCall(CallBase ci)
	{
		// We can only hope to do anything useful if we can ignore things like errno
		// and floating-point exceptions.
		// We already checked the prototype.
		return ci.DoesNotThrow && ci.DoesNotAccessMemory;
	}

	protected static bool InsertSinCosCall(FoldingBuilder b, IRFunction origCallee, Value arg, bool useFloat, ref Value sin, ref Value cos, ref Value sinCos,
		TargetLibraryInfo tli)
	{
		let m = origCallee.mModule;
		let argTy = arg.mType;
		IRType resTy = null;
		StringView name = .();

		let t = Triple(m.mTargetTriple);
		if (useFloat)
		{
			name = "__sincospif_stret";

			// x86_64 can't use {float, float} since that would be returned in both
			// xmm0 and xmm1, which isn't what a real struct would do.
			let context = argTy.mContext;
			resTy = t.IsX86_64 ? context.GetVector(argTy, 2) : context.GetStruct(scope IRType[](argTy, argTy));
		}
		else
		{
			name = "__sincospi_stret";
			resTy = argTy.mContext.GetStruct(scope IRType[](argTy, argTy));
		}

		if (!IsLibFuncEmittable(m, tli, name))
			return false;
		TargetLibraryInfo.GetLibFunc(name, let theLibFunc);
		let callee = GetOrInsertLibFunc(m, tli, theLibFunc, m.mContext.GetFunction(resTy, scope IRType[](argTy), false), origCallee.mAttributes);

		if (let argInst = arg as Instruction)
		{
			// If the argument is an instruction, it must dominate all uses so put our
			// sincos call there.
			b.SetInsertPoint(argInst.mParent, argInst.mNext);
		}
		else
		{
			// Otherwise (e.g. for a constant) the beginning of the function is as
			// good a place as any.
			let entryBB = b.mBlock.mFunc.mFirst;
			b.SetInsertPoint(entryBB, entryBB.mFirst);
		}

		sinCos = b.CreateCall(callee, scope Value[](arg), "sincospi");

		if (sinCos.mType.IsStruct)
		{
			sin = b.CreateExtractValue(sinCos, 0, "sinpi");
			cos = b.CreateExtractValue(sinCos, 1, "cospi");
		}
		else
		{
			sin = b.CreateExtractElement(sinCos, b.GetInt32((uint64)0), "sinpi");
			cos = b.CreateExtractElement(sinCos, b.GetInt32((uint64)1), "cospi");
		}

		return true;
	}

	protected static Value OptimizeSymmetricCall(CallBase ci, bool isEven, FoldingBuilder b)
	{
		Value x = null;
		let src = ci.GetOperand(0);

		if (Match(src, m_OneUse(m_FNeg(m_Value(ref x)))))
		{
			let call = b.CreateCall(ci.CalledFunction, scope Value[](x));
			call.CopyFastMathFlags(ci);
			let callInst = CopyFlags(ci, call);
			if (isEven)
			{
				// Even function: f(-x) = f(x)
				return callInst;
			}
			// Odd function: f(-x) = -f(x)
			return b.CreateFNegFMF(callInst, ci);
		}

		// Even function: f(abs(x)) = f(x), f(copysign(x, y)) = f(x)
		if (isEven && (Match(src, m_FAbs(m_Value(ref x))) || Match(src, m_CopySign(m_Value(ref x), m_Value()))))
		{
			let call = b.CreateCall(ci.CalledFunction, scope Value[](x));
			call.CopyFastMathFlags(ci);
			return CopyFlags(ci, call);
		}

		return null;
	}

	protected static bool IsReportingError(IRFunction callee, CallBase ci, int streamArg)
	{
		if ((callee == null) || !callee.IsDeclaration)
			return false;

		if (streamArg < 0)
			return true;

		// These functions might be considered cold, but only if their stream
		// argument is stderr.
		if (streamArg >= ci.mNumArgs)
			return false;
		let li = AsLoadInst(ci.GetOperand(streamArg));
		if (li == null)
			return false;
		let gv = li.Pointer as GlobalVariable;
		if ((gv == null) || !gv.IsDeclaration)
			return false;
		return gv.Name == "stderr";
	}

	/// Constant folding nan/nanf/nanl.
	protected static Value OptimizeNaN(CallBase ci)
	{
		StringView charSeq = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref charSeq))
			return null;

		// An octal, hexadecimal or binary number fills the mantissa. Bits that do not fit are dropped.
		int radix = 10;
		var digits = charSeq;
		if (digits.StartsWith("0x") || digits.StartsWith("0X"))
		{
			radix = 16;
			digits = digits.Substring(2);
		}
		else if (digits.StartsWith("0b") || digits.StartsWith("0B"))
		{
			radix = 2;
			digits = digits.Substring(2);
		}
		else if (digits.StartsWith("0o"))
		{
			radix = 8;
			digits = digits.Substring(2);
		}
		else if ((digits.Length > 1) && (digits[0] == '0') && digits[1].IsDigit)
		{
			radix = 8;
			digits = digits.Substring(1);
		}
		if (digits.IsEmpty && !charSeq.IsEmpty)
			return null;

		// The second number of a pair stays zero.
		let kind = ci.mType.ScalarType.FloatKind.IsPair ? FloatKind.Double : ci.mType.ScalarType.FloatKind;
		let width = kind.SizeInBits;
		var fill = APInt.Zero(width);
		for (let c in digits)
		{
			let digit = c.IsDigit ? (int)(c - '0') : c.IsLetter ? (int)(c.ToLower - 'a') + 10 : radix;
			if (digit >= radix)
				return null;
			fill = fill * APInt(width, (uint64)radix) + APInt(width, (uint64)digit);
		}
		let nan = APFloat.QuietNaN(kind);
		// The top bit of the fraction makes the NaN quiet.
		return ConstantFP.Get(ci.mType, APFloat(kind, nan.mBits | (fill & APInt.LowBitsSet(width, kind.Precision - 2))).Convert(ci.mType.ScalarType.FloatKind));
	}
}

/// Replaces calls of library functions by cheaper ones or by instructions.
class LibCallSimplifier : LibCallHelpers
{
	FortifiedLibCallSimplifier mFortifiedSimplifier ~ delete _;
	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	DominatorTree mTree;
	DomConditionCache mDomConditions;
	AssumptionCache mAssumptions;
	bool mUnsafeFPShrink;
	delegate void(Instruction inst, Value with) mReplacer;
	delegate void(Instruction inst) mEraser;

	// String and Memory Library Call Optimizations
	Value OptimizeStrCat(CallBase ci, FoldingBuilder b)
	{
		// Extract some information from the instruction
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);

		// See if we can get the length of the input string.
		uint64 len = ValueTracking.GetStringLength(src);
		if (len != 0)
			AnnotateDereferenceableBytes(ci, 1, len);
		else
			return null;
		--len;

		// Unbias length.
		// Handle the simple, do-nothing case: strcat(x, "") -> x
		if (len == 0)
			return dst;

		return CopyFlags(ci, EmitStrLenMemCpy(src, dst, len, b));
	}

	Value EmitStrLenMemCpy(Value src, Value dst, uint64 len, FoldingBuilder b)
	{
		// We need to find the end of the destination string.  That's where the
		// memory is to be moved to. We just generate a call to strlen.
		let dstLen = EmitStrLen(dst, b, mLayout, mLibrary);
		if (dstLen == null)
			return null;

		// Now that we have the destination's length, we must index into the
		// destination's pointer to get the actual memcpy destination (end of
		// the string .. we're concatenating).
		let cpyDst = b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](dstLen), "endptr");

		// We have enough information to now generate the memcpy call to do the
		// concatenation for us.  Make a memcpy to copy the nul byte with align = 1.
		b.CreateMemCpy(cpyDst, 1, src, 1, GetAsSizeT(mLibrary, len + 1, b.Module));
		return dst;
	}

	Value OptimizeStrNCat(CallBase ci, FoldingBuilder b)
	{
		// Extract some information from the instruction.
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		let size = ci.GetOperand(2);
		uint64 len = 0;
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(mLayout)))
			AnnotateNonNullNoUndefBasedOnAccess(ci, 1);

		// We don't do anything if length is not constant.
		let lengthArg = size as ConstantInt;
		if (lengthArg != null)
		{
			len = lengthArg.ZExtValue;
			// strncat(x, c, 0) -> x
			if (len == 0)
				return dst;
		}
		else
			return null;

		// See if we can get the length of the input string.
		uint64 srcLen = ValueTracking.GetStringLength(src);
		if (srcLen != 0)
		{
			AnnotateDereferenceableBytes(ci, 1, srcLen);
			--srcLen;
			// Unbias length.
		}
		else
			return null;

		// strncat(x, "", c) -> x
		if (srcLen == 0)
			return dst;

		// We don't optimize this case.
		if (len < srcLen)
			return null;

		// strncat(x, s, c) -> strcat(x, s)
		// s is constant so the strcat can be optimized further.
		return CopyFlags(ci, EmitStrLenMemCpy(src, dst, srcLen, b));
	}

	Value OptimizeStrChr(CallBase ci, FoldingBuilder b)
	{
		let srcStr = ci.GetOperand(0);
		let charVal = ci.GetOperand(1);
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);

		if (IsOnlyUsedInEqualityComparison(ci, srcStr))
			return MemChrToCharCompare(ci, null, b, mLayout);

		// If the second operand is non-constant, see if we can compute the length
		// of the input string and turn this into memchr.
		let charC = charVal as ConstantInt;
		if (charC == null)
		{
			uint64 len = ValueTracking.GetStringLength(srcStr);
			if (len != 0)
				AnnotateDereferenceableBytes(ci, 0, len);
			else
				return null;

			let callee = ci.CalledFunction;
			let ft = callee.mValueType;
			int intBits = mLibrary.IntSize;
			if (!ft.GetParam(1).IsIntegerOf(intBits))
			{
				// memchr needs 'int'.
				return null;
			}

			int sizeTBits = mLibrary.GetSizeTSize(ci.Module);
			let sizeTTy = ci.Context.GetInt(sizeTBits);
			return CopyFlags(ci, EmitMemChr(srcStr, charVal, ConstantInt.Get(sizeTTy, len), b, mLayout, mLibrary));
			// include nul.
		}

		if (charC.mValue.IsZero)
		{
			let nullPtr = Constant.NullValue(ci.mType);
			if (IsOnlyUsedInEqualityComparison(ci, nullPtr))
			{
				// Pre-empt the transformation to strlen below and fold
				// strchr(A, '\0') == null to false.
				return b.CreateIntToPtr(b.mContext.GetBool(true), ci.mType);
			}
		}

		// Otherwise, the character is a constant, see if the first argument is
		// a string literal.  If so, we can constant fold.
		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(srcStr, ref str))
		{
			if (charC.mValue.IsZero)
			{
				// strchr(p, 0) -> p + strlen(p)
				if (let strLen = EmitStrLen(srcStr, b, mLayout, mLibrary))
					return b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](strLen), "strchr");
			}
			return null;
		}

		// Compute the offset, make sure to handle the case when we're searching for
		// zero (a weird way to spell strlen).
		int i = ((charC.SExtValue & 0xFF) == 0) ? str.Length : Find(str, (uint64)charC.SExtValue);
		if (i == -1)
		{
			// Didn't find the char.  strchr returns null.
			return Constant.NullValue(ci.mType);
		}

		// strchr(s+n,c)  -> gep(s+n+i,c)
		return b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](b.GetInt64((uint64)i)), "strchr");
	}

	Value OptimizeStrRChr(CallBase ci, FoldingBuilder b)
	{
		let srcStr = ci.GetOperand(0);
		let charVal = ci.GetOperand(1);
		let charC = charVal as ConstantInt;
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);

		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(srcStr, ref str))
		{
			// strrchr(s, 0) -> strchr(s, 0)
			if ((charC != null) && charC.mValue.IsZero)
				return CopyFlags(ci, EmitStrChr(srcStr, '\0', b, mLibrary));
			return null;
		}

		int sizeTBits = mLibrary.GetSizeTSize(ci.Module);
		let sizeTTy = ci.Context.GetInt(sizeTBits);

		// Try to expand strrchr to the memrchr nonstandard extension if it's
		// available, or simply fail otherwise.
		uint64 nBytes = (uint64)(str.Length + 1);
		// Include the terminating nul.
		let size = ConstantInt.Get(sizeTTy, nBytes);
		return CopyFlags(ci, EmitMemRChr(srcStr, charVal, size, b, mLayout, mLibrary));
	}

	Value OptimizeStrCmp(CallBase ci, FoldingBuilder b)
	{
		let str1P = ci.GetOperand(0);
		let str2P = ci.GetOperand(1);
		if (str1P == str2P)
		{
			// strcmp(x,x)  -> 0
			return ConstantInt.Get(ci.mType, 0);
		}

		StringView str1 = .();
		StringView str2 = .();
		bool hasStr1 = ValueTracking.GetConstantStringInfo(str1P, ref str1);
		bool hasStr2 = ValueTracking.GetConstantStringInfo(str2P, ref str2);

		// strcmp(x, y)  -> cnst  (if both x and y are constant strings)
		if (hasStr1 && hasStr2)
			return ConstantInt.GetSigned(ci.mType, Compare(str1, str2));

		if (hasStr1 && str1.IsEmpty)
		{
			// strcmp("", x) -> -*x
			return b.CreateNeg(b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, str2P, "strcmpload"), ci.mType));
		}

		if (hasStr2 && str2.IsEmpty)
		{
			// strcmp(x,"") -> *x
			return b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, str1P, "strcmpload"), ci.mType);
		}

		// strcmp(P, "x") -> memcmp(P, "x", 2)
		uint64 len1 = ValueTracking.GetStringLength(str1P);
		if (len1 != 0)
			AnnotateDereferenceableBytes(ci, 0, len1);
		uint64 len2 = ValueTracking.GetStringLength(str2P);
		if (len2 != 0)
			AnnotateDereferenceableBytes(ci, 1, len2);

		if ((len1 != 0) && (len2 != 0))
			return CopyFlags(ci, EmitMemCmp(str1P, str2P, GetAsSizeT(mLibrary, Math.Min(len1, len2), ci.Module), b, mLayout, mLibrary));

		// strcmp to memcmp
		if (!hasStr1 && hasStr2)
		{
			if (CanTransformToMemCmp(ci, str1P, len2, mLayout))
				return CopyFlags(ci, EmitMemCmp(str1P, str2P, GetAsSizeT(mLibrary, len2, ci.Module), b, mLayout, mLibrary));
		}
		else if (hasStr1 && !hasStr2)
		{
			if (CanTransformToMemCmp(ci, str2P, len1, mLayout))
				return CopyFlags(ci, EmitMemCmp(str1P, str2P, GetAsSizeT(mLibrary, len1, ci.Module), b, mLayout, mLibrary));
		}

		AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);
		return null;
	}

	// Optimize a memcmp or, when StrNCmp is true, strncmp call CI with constant
	// arrays LHS and RHS and nonconstant Size.
	Value OptimizeStrNCmp(CallBase ci, FoldingBuilder b)
	{
		let str1P = ci.GetOperand(0);
		let str2P = ci.GetOperand(1);
		let size = ci.GetOperand(2);
		if (str1P == str2P)
		{
			// strncmp(x,x,n)  -> 0
			return ConstantInt.Get(ci.mType, 0);
		}

		if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(mLayout)))
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);
		// Get the length argument if it is constant.
		uint64 length = 0;
		if (let lengthArg = size as ConstantInt)
			length = lengthArg.ZExtValue;
		else
			return OptimizeMemCmpVarSize(ci, str1P, str2P, size, true, b, mLayout);

		if (length == 0)
		{
			// strncmp(x,y,0)   -> 0
			return ConstantInt.Get(ci.mType, 0);
		}

		if (length == 1)
		{
			// strncmp(x,y,1) -> memcmp(x,y,1)
			return CopyFlags(ci, EmitMemCmp(str1P, str2P, size, b, mLayout, mLibrary));
		}

		StringView str1 = .();
		StringView str2 = .();
		bool hasStr1 = ValueTracking.GetConstantStringInfo(str1P, ref str1);
		bool hasStr2 = ValueTracking.GetConstantStringInfo(str2P, ref str2);

		// strncmp(x, y)  -> cnst  (if both x and y are constant strings)
		if (hasStr1 && hasStr2)
		{
			// Avoid truncating the 64-bit Length to 32 bits in ILP32.
			let subStr1 = Substr(str1, length);
			let subStr2 = Substr(str2, length);
			return ConstantInt.GetSigned(ci.mType, Compare(subStr1, subStr2));
		}

		if (hasStr1 && str1.IsEmpty)
		{
			// strncmp("", x, n) -> -*x
			return b.CreateNeg(b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, str2P, "strcmpload"), ci.mType));
		}

		if (hasStr2 && str2.IsEmpty)
		{
			// strncmp(x, "", n) -> *x
			return b.CreateZExt(b.CreateLoad(b.mContext.Int8Type, str1P, "strcmpload"), ci.mType);
		}

		uint64 len1 = ValueTracking.GetStringLength(str1P);
		if (len1 != 0)
			AnnotateDereferenceableBytes(ci, 0, len1);
		uint64 len2 = ValueTracking.GetStringLength(str2P);
		if (len2 != 0)
			AnnotateDereferenceableBytes(ci, 1, len2);

		// strncmp to memcmp
		if (!hasStr1 && hasStr2)
		{
			len2 = Math.Min(len2, length);
			if (CanTransformToMemCmp(ci, str1P, len2, mLayout))
				return CopyFlags(ci, EmitMemCmp(str1P, str2P, GetAsSizeT(mLibrary, len2, ci.Module), b, mLayout, mLibrary));
		}
		else if (hasStr1 && !hasStr2)
		{
			len1 = Math.Min(len1, length);
			if (CanTransformToMemCmp(ci, str2P, len1, mLayout))
				return CopyFlags(ci, EmitMemCmp(str1P, str2P, GetAsSizeT(mLibrary, len1, ci.Module), b, mLayout, mLibrary));
		}

		return null;
	}

	Value OptimizeStrNDup(CallBase ci, FoldingBuilder b)
	{
		let src = ci.GetOperand(0);
		let size = ci.GetOperand(1) as ConstantInt;
		uint64 srcLen = ValueTracking.GetStringLength(src);
		if ((srcLen != 0) && (size != null))
		{
			AnnotateDereferenceableBytes(ci, 0, srcLen);
			if (srcLen <= (size.ZExtValue + 1))
				return CopyFlags(ci, EmitStrDup(src, b, mLibrary));
		}

		return null;
	}

	Value OptimizeStrCpy(CallBase ci, FoldingBuilder b)
	{
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		if (dst == src)
		{
			// strcpy(x,x)  -> x
			return src;
		}

		AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);
		// See if we can get the length of the input string.
		uint64 len = ValueTracking.GetStringLength(src);
		if (len != 0)
			AnnotateDereferenceableBytes(ci, 1, len);
		else
			return null;

		// We have enough information to now generate the memcpy call to do the
		// copy for us.  Make a memcpy to copy the nul byte with align = 1.
		let newCI = b.CreateMemCpy(dst, 1, src, 1, GetAsSizeT(mLibrary, len, ci.Module));
		MergeAttributesAndFlags(newCI, ci);
		return dst;
	}

	Value OptimizeStpCpy(CallBase ci, FoldingBuilder b)
	{
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);

		// stpcpy(d,s) -> strcpy(d,s) if the result is not used.
		if (!ci.HasUses)
			return CopyFlags(ci, EmitStrCpy(dst, src, b, mLibrary));

		if (dst == src)
		{
			// stpcpy(x,x)  -> x+strlen(x)
			let strLen = EmitStrLen(src, b, mLayout, mLibrary);
			return (strLen != null) ? b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](strLen)) : null;
		}

		// See if we can get the length of the input string.
		uint64 len = ValueTracking.GetStringLength(src);
		if (len != 0)
			AnnotateDereferenceableBytes(ci, 1, len);
		else
			return null;

		let lenV = GetAsSizeT(mLibrary, len, ci.Module);
		let dstEnd = b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](GetAsSizeT(mLibrary, len - 1, ci.Module)));

		// We have enough information to now generate the memcpy call to do the
		// copy for us.  Make a memcpy to copy the nul byte with align = 1.
		let newCI = b.CreateMemCpy(dst, 1, src, 1, lenV);
		MergeAttributesAndFlags(newCI, ci);
		return dstEnd;
	}

	// Optimize a call to size_t strlcpy(char*, const char*, size_t).
	Value OptimizeStrLCpy(CallBase ci, FoldingBuilder b)
	{
		let size = ci.GetOperand(2);
		if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(mLayout)))
		{
			// Like snprintf, the function stores into the destination only when
			// the size argument is nonzero.
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		}
		// The function reads the source argument regardless of Size (it returns
		// its length).
		AnnotateNonNullNoUndefBasedOnAccess(ci, 1);

		uint64 nBytes = 0;
		if (let sizeC = size as ConstantInt)
			nBytes = sizeC.ZExtValue;
		else
			return null;

		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		if (nBytes <= 1)
		{
			if (nBytes == 1)
			{
				// For a call to strlcpy(D, S, 1) first store a nul in *D.
				b.CreateStore(b.GetInt8(0), dst);
			}

			// Transform strlcpy(D, S, 0) to a call to strlen(S).
			return CopyFlags(ci, EmitStrLen(src, b, mLayout, mLibrary));
		}

		// Try to determine the length of the source, substituting its size
		// when it's not nul-terminated (as it's required to be) to avoid
		// reading past its end.
		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(src, ref str, false))
			return null;

		// Without a nul this is the greatest number.
		uint64 srcLen = (uint64)Find(str, 0);
		// Set if the terminating nul should be copied by the call to memcpy
		// below.
		bool nulTerm = srcLen < nBytes;

		if (nulTerm)
		{
			// Overwrite NBytes with the number of bytes to copy, including
			// the terminating nul.
			nBytes = srcLen + 1;
		}
		else
		{
			// Set the length of the source for the function to return to its
			// size, and cap NBytes at the same.
			srcLen = Math.Min(srcLen, (uint64)str.Length);
			nBytes = Math.Min(nBytes - 1, srcLen);
		}

		if (srcLen == 0)
		{
			// Transform strlcpy(D, "", N) to (*D = '\0, 0).
			b.CreateStore(b.GetInt8(0), dst);
			return ConstantInt.Get(ci.mType, 0);
		}

		// Transform strlcpy(D, S, N) to memcpy(D, S, N') where N' is the lower
		// bound on strlen(S) + 1 and N, optionally followed by a nul store to
		// D[N' - 1] if necessary.
		let newCI = b.CreateMemCpy(dst, 1, src, 1, GetAsSizeT(mLibrary, nBytes, ci.Module));
		MergeAttributesAndFlags(newCI, ci);

		if (!nulTerm)
		{
			let endOff = ConstantInt.Get(ci.mType, nBytes);
			let endPtr = b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](endOff));
			b.CreateStore(b.GetInt8(0), endPtr);
		}

		// Like snprintf, strlcpy returns the number of nonzero bytes that would
		// have been copied if the bound had been sufficiently big (which in this
		// case is strlen(Src)).
		return ConstantInt.Get(ci.mType, srcLen);
	}

	// Optimize a call CI to either stpncpy when RetEnd is true, or to strncpy
	// otherwise.
	Value OptimizeStringNCpy(CallBase ci, bool retEnd, FoldingBuilder b)
	{
		let dst = ci.GetOperand(0);
		var src = ci.GetOperand(1);
		let size = ci.GetOperand(2);

		if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(mLayout)))
		{
			// Both st{p,r}ncpy(D, S, N) access the source and destination arrays
			// only when N is nonzero.
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
			AnnotateNonNullNoUndefBasedOnAccess(ci, 1);
		}

		// If the "bound" argument is known set N to it.  Otherwise set it to
		// uint64.MaxValue and handle it later.
		uint64 n = uint64.MaxValue;
		if (let sizeC = size as ConstantInt)
			n = sizeC.ZExtValue;

		if (n == 0)
		{
			// Fold st{p,r}ncpy(D, S, 0) to D.
			return dst;
		}

		if (n == 1)
		{
			let charTy = b.mContext.Int8Type;
			let charVal = b.CreateLoad(charTy, src, "stxncpy.char0");
			b.CreateStore(charVal, dst);
			if (!retEnd)
			{
				// Transform strncpy(D, S, 1) to return (*D = *S), D.
				return dst;
			}

			// Transform stpncpy(D, S, 1) to return (*D = *S) ? D + 1 : D.
			let zeroChar = ConstantInt.Get(charTy, 0);
			let cmp = b.CreateICmpEQ(charVal, zeroChar, "stpncpy.char0cmp");

			let off1 = b.GetInt32(1);
			let endPtr = b.CreateInBoundsGEP(charTy, dst, scope Value[](off1), "stpncpy.end");
			return b.CreateSelect(cmp, dst, endPtr, "stpncpy.sel");
		}

		// If the length of the input string is known set SrcLen to it.
		uint64 srcLen = ValueTracking.GetStringLength(src);
		if (srcLen != 0)
			AnnotateDereferenceableBytes(ci, 1, srcLen);
		else
			return null;

		--srcLen;

		// Unbias length.
		if (srcLen == 0)
		{
			// Transform st{p,r}ncpy(D, "", N) to memset(D, '\0', N) for any N.
			let attributes = ci.mAttributes.GetParam(0);
			let memSetAlign = attributes?.Get(.Alignment)?.mInt ?? 1;
			let newCI = b.CreateMemSet(dst, b.GetInt8(0), size, memSetAlign);
			newCI.mAttributes.SetParam(0, Merge(newCI.mAttributes.GetParam(0), attributes, ci.Context));
			CopyFlags(ci, newCI);
			return dst;
		}

		if (n > (srcLen + 1))
		{
			if (n > 128)
			{
				// Bail if N is large or unknown.
				return null;
			}

			// st{p,r}ncpy(D, "a", N) -> memcpy(D, "a\0\0\0", N) for N <= 128.
			StringView str = .();
			if (!ValueTracking.GetConstantStringInfo(src, ref str))
				return null;
			let srcStr = scope String(str);
			// Create a bigger, nul-padded array with the same length, SrcLen,
			// as the original string.
			srcStr.Append('\0', (int)n - srcStr.Length);
			src = b.CreateGlobalString(srcStr, "str", false);
		}

		// st{p,r}ncpy(D, S, N) -> memcpy(align 1 D, align 1 S, N) when both
		// S and N are constant.
		let newCI = b.CreateMemCpy(dst, 1, src, 1, GetAsSizeT(mLibrary, n, ci.Module));
		MergeAttributesAndFlags(newCI, ci);
		if (!retEnd)
			return dst;

		// stpncpy(D, S, N) returns the address of the first null in D if it writes
		// one, otherwise D + N.
		let off = b.GetInt64(Math.Min(srcLen, n));
		return b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](off), "endptr");
	}

	/// Shared code to optimize strlen+wcslen and strnlen+wcsnlen.
	Value OptimizeStringLength(CallBase ci, FoldingBuilder b, int charSize, Value bound = null)
	{
		let src = ci.GetOperand(0);
		let charTy = b.mContext.GetInt(charSize);

		if (ValueTracking.IsOnlyUsedInZeroEqualityComparison(ci) && ((bound == null) || ValueTracking.IsKnownNonZero(bound, SimplifyQuery(mLayout))))
		{
			// Fold strlen:
			//   strlen(x) != 0 --> *x != 0
			//   strlen(x) == 0 --> *x == 0
			// and likewise strnlen with constant N > 0:
			//   strnlen(x, N) != 0 --> *x != 0
			//   strnlen(x, N) == 0 --> *x == 0
			return b.CreateZExt(b.CreateLoad(charTy, src, "char0"), ci.mType);
		}

		if (bound != null)
		{
			if (let boundCst = bound as ConstantInt)
			{
				if (boundCst.mValue.IsZero)
				{
					// Fold strnlen(s, 0) -> 0 for any s, constant or otherwise.
					return ConstantInt.Get(ci.mType, 0);
				}

				if (boundCst.mValue.IsOne)
				{
					// Fold strnlen(s, 1) -> *s ? 1 : 0 for any s.
					let charVal = b.CreateLoad(charTy, src, "strnlen.char0");
					let zeroChar = ConstantInt.Get(charTy, 0);
					let cmp = b.CreateICmpNE(charVal, zeroChar, "strnlen.char0cmp");
					return b.CreateZExt(cmp, ci.mType);
				}
			}
		}

		{
			uint64 len = ValueTracking.GetStringLength(src, charSize);
			if (len != 0)
			{
				let lenC = ConstantInt.Get(ci.mType, len - 1);
				// Fold strlen("xyz") -> 3 and strnlen("xyz", 2) -> 2
				// and strnlen("xyz", Bound) -> min(3, Bound) for nonconstant Bound.
				if (bound != null)
					return b.CreateBinaryIntrinsic(.Umin, lenC, bound);
				return lenC;
			}
		}

		if (bound != null)
		{
			// Punt for strnlen for now.
			return null;
		}

		// If s is a constant pointer pointing to a string literal, we can fold
		// strlen(s + x) to strlen(s) - x, when x is known to be in the range
		// [0, strlen(s)] or the string has a single null terminator '\0' at the end.
		// We only try to simplify strlen when the pointer s points to an array
		// of CharSize elements. Otherwise, we would need to scale the offset x before
		// doing the subtraction. This will make the optimization more complex, and
		// it's not very useful because calling strlen for a pointer of other types is
		// very uncommon.
		if (let gep = AsGEPOperator(src))
		{
			int bw = mLayout.IndexBits(gep.mType.AddressSpace);
			let varOffsets = scope List<(Value mValue, APInt mScale)>();
			var constOffset = APInt.Zero(bw);
			// Check the gep is a single variable offset.
			if (!CollectOffset((User)gep, mLayout, bw, varOffsets, ref constOffset) || (varOffsets.Count != 1) || !constOffset.IsZero ||
				!varOffsets[0].mScale.IsValue((uint64)charSize / 8))
				return null;

			ConstantDataArraySlice slice = .();
			if (ValueTracking.GetConstantDataArrayInfo(gep.GetOperand(0), ref slice, charSize))
			{
				uint64 nullTermIdx = 0;
				if (slice.mArray == null)
					nullTermIdx = 0;
				else
				{
					nullTermIdx = uint64.MaxValue;
					for (uint64 i < slice.mLength)
					{
						if (slice[(int)i] == 0)
						{
							nullTermIdx = i;
							break;
						}
					}
					// If the string does not have '\0', leave it to strlen to compute
					// its length.
					if (nullTermIdx == uint64.MaxValue)
						return null;
				}

				var offset = varOffsets[0].mValue;
				let known = ValueTracking.ComputeKnownBits(offset, SimplifyQuery(mLayout, ci));

				// If Offset is not provably in the range [0, NullTermIdx], we can still
				// optimize if we can prove that the program has undefined behavior when
				// Offset is outside that range. That is the case when GEP->getOperand(0)
				// is a pointer to an object whose memory extent is NullTermIdx+1.
				if ((known.IsNonNegative && known.MaxValue.ULe(nullTermIdx)) ||
					((gep.GetOperand(0) is GlobalVariable) && (nullTermIdx == (slice.mLength - 1))))
				{
					offset = b.CreateSExtOrTrunc(offset, ci.mType);
					return b.CreateSub(ConstantInt.Get(ci.mType, nullTermIdx), offset);
				}
			}
		}

		// strlen(x?"foo":"bars") --> x ? 3 : 4
		if (let si = AsSelectInst(src))
		{
			uint64 lenTrue = ValueTracking.GetStringLength(si.GetOperand(1), charSize);
			uint64 lenFalse = ValueTracking.GetStringLength(si.GetOperand(2), charSize);
			if ((lenTrue != 0) && (lenFalse != 0))
			{
				return b.CreateSelect(si.GetOperand(0), ConstantInt.Get(ci.mType, lenTrue - 1), ConstantInt.Get(ci.mType, lenFalse - 1));
			}
		}

		return null;
	}

	Value OptimizeStrLen(CallBase ci, FoldingBuilder b)
	{
		if (let v = OptimizeStringLength(ci, b, 8))
			return v;
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		return null;
	}

	Value OptimizeStrNLen(CallBase ci, FoldingBuilder b)
	{
		let bound = ci.GetOperand(1);
		if (let v = OptimizeStringLength(ci, b, 8, bound))
			return v;

		if (ValueTracking.IsKnownNonZero(bound, SimplifyQuery(mLayout)))
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		return null;
	}

	Value OptimizeWcslen(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		int wCharSize = mLibrary.GetWCharSize(m) * 8;
		// We cannot perform this optimization without wchar_size metadata.
		if (wCharSize == 0)
			return null;

		return OptimizeStringLength(ci, b, wCharSize);
	}

	Value OptimizeStrPBrk(CallBase ci, FoldingBuilder b)
	{
		StringView s1 = .();
		StringView s2 = .();
		bool hasS1 = ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref s1);
		bool hasS2 = ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref s2);

		// strpbrk(s, "") -> nullptr
		// strpbrk("", s) -> nullptr
		if ((hasS1 && s1.IsEmpty) || (hasS2 && s2.IsEmpty))
			return Constant.NullValue(ci.mType);

		// Constant folding.
		if (hasS1 && hasS2)
		{
			int i = FindFirst(s1, s2, true);
			if (i == -1)
			{
				// No match.
				return Constant.NullValue(ci.mType);
			}

			return b.CreateInBoundsGEP(b.mContext.Int8Type, ci.GetOperand(0), scope Value[](b.GetInt64((uint64)i)), "strpbrk");
		}

		// strpbrk(s, "a") -> strchr(s, 'a')
		if (hasS2 && (s2.Length == 1))
			return CopyFlags(ci, EmitStrChr(ci.GetOperand(0), s2[0], b, mLibrary));

		return null;
	}

	Value OptimizeStrTo(CallBase ci, FoldingBuilder b)
	{
		let endPtr = ci.GetOperand(1);
		if (endPtr is ConstantPointerNull)
		{
			// With a null EndPtr, this function won't capture the main argument.
			// It would be readonly too, except that it still may write to errno.
			ci.AddParamAttr(0, .Captures);
		}

		return null;
	}

	Value OptimizeStrSpn(CallBase ci, FoldingBuilder b)
	{
		StringView s1 = .();
		StringView s2 = .();
		bool hasS1 = ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref s1);
		bool hasS2 = ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref s2);

		// strspn(s, "") -> 0
		// strspn("", s) -> 0
		if ((hasS1 && s1.IsEmpty) || (hasS2 && s2.IsEmpty))
			return Constant.NullValue(ci.mType);

		// Constant folding.
		if (hasS1 && hasS2)
		{
			int pos = FindFirst(s1, s2, false);
			if (pos == -1)
				pos = s1.Length;
			return ConstantInt.Get(ci.mType, (uint64)pos);
		}

		return null;
	}

	Value OptimizeStrCSpn(CallBase ci, FoldingBuilder b)
	{
		StringView s1 = .();
		StringView s2 = .();
		bool hasS1 = ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref s1);
		bool hasS2 = ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref s2);

		// strcspn("", s) -> 0
		if (hasS1 && s1.IsEmpty)
			return Constant.NullValue(ci.mType);

		// Constant folding.
		if (hasS1 && hasS2)
		{
			int pos = FindFirst(s1, s2, true);
			if (pos == -1)
				pos = s1.Length;
			return ConstantInt.Get(ci.mType, (uint64)pos);
		}

		// strcspn(s, "") -> strlen(s)
		if (hasS2 && s2.IsEmpty)
			return CopyFlags(ci, EmitStrLen(ci.GetOperand(0), b, mLayout, mLibrary));

		return null;
	}

	Value OptimizeStrStr(CallBase ci, FoldingBuilder b)
	{
		// fold strstr(x, x) -> x.
		if (ci.GetOperand(0) == ci.GetOperand(1))
			return ci.GetOperand(0);

		// fold strstr(a, b) == a -> strncmp(a, b, strlen(b)) == 0
		if (IsOnlyUsedInEqualityComparison(ci, ci.GetOperand(0)))
		{
			let strLen = EmitStrLen(ci.GetOperand(1), b, mLayout, mLibrary);
			if (strLen == null)
				return null;
			let strNCmp = EmitStrNCmp(ci.GetOperand(0), ci.GetOperand(1), strLen, b, mLayout, mLibrary);
			if (strNCmp == null)
				return null;
			for (let u in ci.Users)
			{
				let old = (CmpInst)u;
				let cmp = b.CreateICmp(old.mPredicate, strNCmp, Constant.NullValue(strNCmp.mType), "cmp");
				ReplaceAllUsesWith(old, cmp);
			}
			return ci;
		}

		// See if either input string is a constant string.
		StringView searchStr = .();
		StringView toFindStr = .();
		bool hasStr1 = ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref searchStr);
		bool hasStr2 = ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref toFindStr);

		// fold strstr(x, "") -> x.
		if (hasStr2 && toFindStr.IsEmpty)
			return ci.GetOperand(0);

		// If both strings are known, constant fold it.
		if (hasStr1 && hasStr2)
		{
			int offset = searchStr.IndexOf(toFindStr);

			if (offset == -1)
			{
				// strstr("foo", "bar") -> null
				return Constant.NullValue(ci.mType);
			}

			// strstr("abcd", "bc") -> gep((char*)"abcd", 1)
			return b.CreateInBoundsGEP(b.mContext.Int8Type, ci.GetOperand(0), scope Value[](b.GetInt64((uint64)offset)), "strstr");
		}

		// fold strstr(x, "y") -> strchr(x, 'y').
		if (hasStr2 && (toFindStr.Length == 1))
			return EmitStrChr(ci.GetOperand(0), toFindStr[0], b, mLibrary);

		AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);
		return null;
	}

	Value OptimizeMemRChr(CallBase ci, FoldingBuilder b)
	{
		let srcStr = ci.GetOperand(0);
		let size = ci.GetOperand(2);
		AnnotateNonNullAndDereferenceable(ci, size, mLayout, 0);
		var charVal = ci.GetOperand(1);
		let lenC = size as ConstantInt;
		let nullPtr = Constant.NullValue(ci.mType);

		if (lenC != null)
		{
			if (lenC.mValue.IsZero)
			{
				// Fold memrchr(x, y, 0) --> null.
				return nullPtr;
			}

			if (lenC.mValue.IsOne)
			{
				// Fold memrchr(x, y, 1) --> *x == y ? x : null for any x and y,
				// constant or otherwise.
				let val = b.CreateLoad(b.mContext.Int8Type, srcStr, "memrchr.char0");
				// Slice off the character's high end bits.
				charVal = b.CreateTrunc(charVal, b.mContext.Int8Type);
				let cmp = b.CreateICmpEQ(val, charVal, "memrchr.char0cmp");
				return b.CreateSelect(cmp, srcStr, nullPtr, "memrchr.sel");
			}
		}

		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(srcStr, ref str, false))
			return null;

		if (str.Length == 0)
		{
			// If the array is empty fold memrchr(A, C, N) to null for any value
			// of C and N on the basis that the only valid value of N is zero
			// (otherwise the call is undefined).
			return nullPtr;
		}

		uint64 endOff = uint64.MaxValue;
		if (lenC != null)
		{
			endOff = lenC.ZExtValue;
			if ((uint64)str.Length < endOff)
			{
				// Punt out-of-bounds accesses to sanitizers and/or libc.
				return null;
			}
		}

		if (let charC = charVal as ConstantInt)
		{
			// Fold memrchr(S, C, N) for a constant C.
			int pos = -1;
			for (int i < (int)Math.Min(endOff, (uint64)str.Length))
			{
				if (str[i] == (char8)(uint8)charC.ZExtValue)
					pos = i;
			}
			if (pos == -1)
			{
				// When the character is not in the source array fold the result
				// to null regardless of Size.
				return nullPtr;
			}

			if (lenC != null)
			{
				// Fold memrchr(s, c, N) --> s + Pos for constant N > Pos.
				return b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](b.GetInt64((uint64)pos)));
			}

			if (str.IndexOf(str[pos]) == pos)
			{
				// When there is just a single occurrence of C in S, i.e., the one
				// in Str[Pos], fold
				//   memrchr(s, c, N) --> N <= Pos ? null : s + Pos
				// for nonconstant N.
				let cmp = b.CreateICmpULE(size, ConstantInt.Get(size.mType, (uint64)pos), "memrchr.cmp");
				let srcPlus = b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](b.GetInt64((uint64)pos)), "memrchr.ptr_plus");
				return b.CreateSelect(cmp, nullPtr, srcPlus, "memrchr.sel");
			}
		}

		// Truncate the string to search at most EndOff characters.
		str = Substr(str, endOff);
		if (FindFirst(str, str.Substring(0, 1), false) != -1)
			return null;

		// If the source array consists of all equal characters, then for any
		// C and N (whether in bounds or not), fold memrchr(S, C, N) to
		//   N != 0 && *S == C ? S + N - 1 : null
		let sizeTy = size.mType;
		let int8Ty = b.mContext.Int8Type;
		let nNeZ = b.CreateICmpNE(size, ConstantInt.Get(sizeTy, 0));
		// Slice off the sought character's high end bits.
		charVal = b.CreateTrunc(charVal, int8Ty);
		let cEqS0 = b.CreateICmpEQ(ConstantInt.Get(int8Ty, (uint64)(uint8)str[0]), charVal);
		let and = b.CreateLogicalAnd(nNeZ, cEqS0);
		let sizeM1 = b.CreateSub(size, ConstantInt.Get(sizeTy, 1));
		let srcPlus = b.CreateInBoundsGEP(int8Ty, srcStr, scope Value[](sizeM1), "memrchr.ptr_plus");
		return b.CreateSelect(and, srcPlus, nullPtr, "memrchr.sel");
	}

	Value OptimizeMemChr(CallBase ci, FoldingBuilder b)
	{
		let srcStr = ci.GetOperand(0);
		let size = ci.GetOperand(2);

		if (ValueTracking.IsKnownNonZero(size, SimplifyQuery(mLayout)))
		{
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
			if (IsOnlyUsedInEqualityComparison(ci, srcStr))
				return MemChrToCharCompare(ci, size, b, mLayout);
		}

		var charVal = ci.GetOperand(1);
		let charC = charVal as ConstantInt;
		let lenC = size as ConstantInt;
		let nullPtr = Constant.NullValue(ci.mType);

		// memchr(x, y, 0) -> null
		if (lenC != null)
		{
			if (lenC.mValue.IsZero)
				return nullPtr;

			if (lenC.mValue.IsOne)
			{
				// Fold memchr(x, y, 1) --> *x == y ? x : null for any x and y,
				// constant or otherwise.
				let val = b.CreateLoad(b.mContext.Int8Type, srcStr, "memchr.char0");
				// Slice off the character's high end bits.
				charVal = b.CreateTrunc(charVal, b.mContext.Int8Type);
				let cmp = b.CreateICmpEQ(val, charVal, "memchr.char0cmp");
				return b.CreateSelect(cmp, srcStr, nullPtr, "memchr.sel");
			}
		}

		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(srcStr, ref str, false))
			return null;

		if (charC != null)
		{
			int pos = Find(str, charC.ZExtValue);
			if (pos == -1)
			{
				// When the character is not in the source array fold the result
				// to null regardless of Size.
				return nullPtr;
			}

			// Fold memchr(s, c, n) -> n <= Pos ? null : s + Pos
			// When the constant Size is less than or equal to the character
			// position also fold the result to null.
			let cmp = b.CreateICmpULE(size, ConstantInt.Get(size.mType, (uint64)pos), "memchr.cmp");
			let srcPlus = b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](b.GetInt64((uint64)pos)), "memchr.ptr");
			return b.CreateSelect(cmp, nullPtr, srcPlus);
		}

		if (str.Length == 0)
		{
			// If the array is empty fold memchr(A, C, N) to null for any value
			// of C and N on the basis that the only valid value of N is zero
			// (otherwise the call is undefined).
			return nullPtr;
		}

		if (lenC != null)
			str = Substr(str, lenC.ZExtValue);

		int pos = FindFirst(str, str.Substring(0, 1), false);
		if ((pos == -1) || (FindFirst(str, str.Substring(pos, 1), false, pos) == -1))
		{
			// If the source array consists of at most two consecutive sequences
			// of the same characters, then for any C and N (whether in bounds or
			// not), fold memchr(S, C, N) to
			//   N != 0 && *S == C ? S : null
			// or for the two sequences to:
			//   N != 0 && *S == C ? S : (N > Pos && S[Pos] == C ? S + Pos : null)
			//   ^Sel2                   ^Sel1 are denoted above.
			// The latter makes it also possible to fold strchr() calls with strings
			// of the same characters.
			let sizeTy = size.mType;
			let int8Ty = b.mContext.Int8Type;

			// Slice off the sought character's high end bits.
			charVal = b.CreateTrunc(charVal, int8Ty);

			Value sel1 = nullPtr;
			if (pos != -1)
			{
				// Handle two consecutive sequences of the same characters.
				let posVal = ConstantInt.Get(sizeTy, (uint64)pos);
				let strPos = ConstantInt.Get(int8Ty, (uint64)(uint8)str[pos]);
				let cEqSPos = b.CreateICmpEQ(charVal, strPos);
				let nGtPos = b.CreateICmp(.IUGT, size, posVal);
				let and = b.CreateAnd(cEqSPos, nGtPos);
				let srcPlus = b.CreateInBoundsGEP(b.mContext.Int8Type, srcStr, scope Value[](posVal));
				sel1 = b.CreateSelect(and, srcPlus, nullPtr, "memchr.sel1");
			}

			let str0 = ConstantInt.Get(int8Ty, (uint64)(uint8)str[0]);
			let cEqS0 = b.CreateICmpEQ(str0, charVal);
			let nNeZ = b.CreateICmpNE(size, ConstantInt.Get(sizeTy, 0));
			let and = b.CreateAnd(nNeZ, cEqS0);
			return b.CreateSelect(and, srcStr, sel1, "memchr.sel2");
		}

		if (lenC == null)
		{
			if (IsOnlyUsedInEqualityComparison(ci, srcStr))
			{
				// S is dereferenceable so it's safe to load from it and fold
				//   memchr(S, C, N) == S to N && *S == C for any C and N.
				// TODO: This is safe even for nonconstant S.
				return MemChrToCharCompare(ci, size, b, mLayout);
			}

			// From now on we need a constant length and constant array.
			return null;
		}

		bool optForSize = ci.Func.HasOptSize;

		// If the char is variable but the input str and length are not we can turn
		// this memchr call into a simple bit field test. Of course this only works
		// when the return value is only checked against null.
		//
		// It would be really nice to reuse switch lowering here but we can't change
		// the CFG at this point.
		//
		// memchr("\r\n", C, 2) != nullptr -> (1 << C & ((1 << '\r') | (1 << '\n')))
		// != 0
		//   after bounds check.
		if (optForSize || str.IsEmpty || !ValueTracking.IsOnlyUsedInZeroEqualityComparison(ci))
			return null;

		int max = 0;
		for (let c in str)
			max = Math.Max(max, (int)(uint8)c);

		// Make sure the bit field we're about to create fits in a register on the
		// target.
		// FIXME: On a 64 bit architecture this prevents us from using the
		// interesting range of alpha ascii chars. We could do better by emitting
		// two bitfields or shifting the range by 64 if no lower chars are used.
		bool fits = false;
		for (let width in mLayout.mLegalIntWidths)
			fits |= max + 1 <= width;
		if (!fits)
		{
			// Build chain of ORs
			// Transform:
			//    memchr("abcd", C, 4) != nullptr
			// to:
			//    (C == 'a' || C == 'b' || C == 'c' || C == 'd') != 0
			let sortedStr = scope List<int8>();
			for (let c in str)
				sortedStr.Add((int8)c);
			sortedStr.Sort();
			// Compute the number of of non-contiguous ranges.
			int nonContRanges = 1;
			for (int i = 1; i < sortedStr.Count; i++)
			{
				if (sortedStr[i] > (int)sortedStr[i - 1] + 1)
					nonContRanges++;
			}

			// Restrict this optimization to profitable cases with one or two range
			// checks.
			if (nonContRanges > 2)
				return null;

			// Slice off the character's high end bits.
			charVal = b.CreateTrunc(charVal, b.mContext.Int8Type);

			let charCompares = scope List<Value>();
			for (let c in sortedStr)
				charCompares.Add(b.CreateICmpEQ(charVal, b.GetInt8((uint8)c)));

			return b.CreateIntToPtr(b.CreateOr(charCompares), ci.mType);
		}

		// For the bit field use a power-of-2 type with at least 8 bits to avoid
		// creating unnecessary illegal types.
		int width = 8;
		while (width <= max)
			width *= 2;

		// Now build the bit field.
		var bitfield = APInt.Zero(width);
		for (let c in str)
			bitfield = bitfield.WithBit((uint8)c, true);
		let bitfieldC = ConstantInt.Get(b.mContext.GetInt(width), bitfield);

		// Adjust width of "C" to the bitfield width, then mask off the high bits.
		var index = b.CreateZExtOrTrunc(charVal, bitfieldC.mType);
		index = b.CreateAnd(index, b.mContext.GetInt(b.mContext.GetInt(width), 0xFF));

		// First check that the bit field access is within bounds.
		let bounds = b.CreateICmp(.IULT, index, b.mContext.GetInt(b.mContext.GetInt(width), (uint64)width), "memchr.bounds");

		// Create code that checks if the given bit is set in the field.
		let shl = b.CreateShl(b.mContext.GetInt(b.mContext.GetInt(width), 1), index);
		let bits = b.CreateIsNotNull(b.CreateAnd(shl, bitfieldC), "memchr.bits");

		// Finally merge both checks and cast to pointer type. The inttoptr
		// implicitly zexts the i1 to intptr type.
		return b.CreateIntToPtr(b.CreateLogicalAnd(bounds, bits, "memchr"), ci.mType);
	}

	// Most simplifications for memcmp also apply to bcmp.
	Value OptimizeMemCmpBCmpCommon(CallBase ci, FoldingBuilder b)
	{
		let lhs = ci.GetOperand(0);
		let rhs = ci.GetOperand(1);
		let size = ci.GetOperand(2);

		AnnotateNonNullAndDereferenceable(ci, size, mLayout, 0, 1);

		if (let res = OptimizeMemCmpVarSize(ci, lhs, rhs, size, false, b, mLayout))
			return res;

		// Handle constant Size.
		let lenC = size as ConstantInt;
		if (lenC == null)
			return null;

		return OptimizeMemCmpConstantSize(ci, lhs, rhs, lenC.ZExtValue, b, mLayout);
	}

	Value OptimizeMemCmp(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		if (let v = OptimizeMemCmpBCmpCommon(ci, b))
			return v;

		// memcmp(x, y, Len) == 0 -> bcmp(x, y, Len) == 0
		// bcmp can be more efficient than memcmp because it only has to know that
		// there is a difference, not how different one is to the other.
		if (IsLibFuncEmittable(m, mLibrary, .Bcmp) && ValueTracking.IsOnlyUsedInZeroEqualityComparison(ci))
		{
			let lhs = ci.GetOperand(0);
			let rhs = ci.GetOperand(1);
			let size = ci.GetOperand(2);
			return CopyFlags(ci, EmitBCmp(lhs, rhs, size, b, mLayout, mLibrary));
		}

		return null;
	}

	Value OptimizeBCmp(CallBase ci, FoldingBuilder b)
	{
		return OptimizeMemCmpBCmpCommon(ci, b);
	}

	Value OptimizeMemCpy(CallBase ci, FoldingBuilder b)
	{
		let size = ci.GetOperand(2);
		AnnotateNonNullAndDereferenceable(ci, size, mLayout, 0, 1);
		if (IsIntrinsicInst(ci))
			return null;

		// memcpy(x, y, n) -> llvm.memcpy(align 1 x, align 1 y, n)
		let newCI = b.CreateMemCpy(ci.GetOperand(0), 1, ci.GetOperand(1), 1, size);
		MergeAttributesAndFlags(newCI, ci);
		return ci.GetOperand(0);
	}

	Value OptimizeMemCCpy(CallBase ci, FoldingBuilder b)
	{
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		let stopChar = ci.GetOperand(2) as ConstantInt;
		let n = ci.GetOperand(3) as ConstantInt;
		StringView srcStr = .();
		if (!ci.HasUses && (dst == src))
			return dst;
		// memccpy(d, s, c, 0) -> nullptr
		if (n != null)
		{
			if (n.IsNullValue)
				return Constant.NullValue(ci.mType);
			if (!ValueTracking.GetConstantStringInfo(src, ref srcStr, false) || (stopChar == null))
			{
				// TODO: Handle zeroinitializer.
				return null;
			}
		}
		else
			return null;

		// Wrap arg 'c' of type int to char
		int pos = Find(srcStr, (uint64)stopChar.SExtValue);
		if (pos == -1)
		{
			if (n.ZExtValue <= (uint64)srcStr.Length)
			{
				CopyFlags(ci, b.CreateMemCpy(dst, 1, src, 1, ci.GetOperand(3)));
				return Constant.NullValue(ci.mType);
			}
			return null;
		}

		let newN = ConstantInt.Get(n.mType, Math.Min((uint64)(pos + 1), n.ZExtValue));
		// memccpy -> llvm.memcpy
		CopyFlags(ci, b.CreateMemCpy(dst, 1, src, 1, newN));
		return ((uint64)(pos + 1) <= n.ZExtValue) ? b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](newN)) :
			Constant.NullValue(ci.mType);
	}

	Value OptimizeMemPCpy(CallBase ci, FoldingBuilder b)
	{
		let dst = ci.GetOperand(0);
		let n = ci.GetOperand(2);
		// mempcpy(x, y, n) -> llvm.memcpy(align 1 x, align 1 y, n), x + n
		let newCI = b.CreateMemCpy(dst, 1, ci.GetOperand(1), 1, n);
		// Propagate attributes, but memcpy has no return value, so make sure that
		// any return attributes are compliant.
		// TODO: Attach return value attributes to the 1st operand to preserve them?
		MergeAttributesAndFlags(newCI, ci);
		return b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](n));
	}

	Value OptimizeMemMove(CallBase ci, FoldingBuilder b)
	{
		let size = ci.GetOperand(2);
		AnnotateNonNullAndDereferenceable(ci, size, mLayout, 0, 1);
		if (IsIntrinsicInst(ci))
			return null;

		// memmove(x, y, n) -> llvm.memmove(align 1 x, align 1 y, n)
		let newCI = b.CreateMemMove(ci.GetOperand(0), 1, ci.GetOperand(1), 1, size);
		MergeAttributesAndFlags(newCI, ci);
		return ci.GetOperand(0);
	}

	Value OptimizeMemSet(CallBase ci, FoldingBuilder b)
	{
		let size = ci.GetOperand(2);
		AnnotateNonNullAndDereferenceable(ci, size, mLayout, 0);
		if (IsIntrinsicInst(ci))
			return null;

		// memset(p, v, n) -> llvm.memset(align 1 p, v, n)
		let val = b.CreateIntCast(ci.GetOperand(1), b.mContext.Int8Type, false);
		let newCI = b.CreateMemSet(ci.GetOperand(0), val, size, 1);
		MergeAttributesAndFlags(newCI, ci);
		return ci.GetOperand(0);
	}

	Value OptimizeRealloc(CallBase ci, FoldingBuilder b)
	{
		if (ci.GetOperand(0) is ConstantPointerNull)
			return CopyFlags(ci, EmitMalloc(ci.GetOperand(1), b, mLayout, mLibrary));

		return null;
	}

	// Hints for hot and cold calls of operator new are off by default upstream, and there is no option for them here.

	// cabs(z) -> sqrt((creal(z)*creal(z)) + (cimag(z)*cimag(z)))
	Value OptimizeCAbs(CallBase ci, FoldingBuilder b)
	{
		Value real = null;
		Value imag = null;

		if (ci.mNumArgs == 1)
		{
			if (!ci.IsFast)
				return null;

			let op = ci.GetOperand(0);

			real = b.CreateExtractValue(op, 0, "real");
			imag = b.CreateExtractValue(op, 1, "imag");
		}
		else
		{
			real = ci.GetOperand(0);
			imag = ci.GetOperand(1);

			// if real or imaginary part is zero, simplify to abs(cimag(z))
			// or abs(creal(z))
			Value absOp = null;
			if (let constReal = real as ConstantFP)
			{
				if (constReal.mValue.IsZero)
					absOp = imag;
			}
			else if (let constImag = imag as ConstantFP)
			{
				if (constImag.mValue.IsZero)
					absOp = real;
			}

			if (absOp != null)
				return CopyFlags(ci, b.CreateUnaryIntrinsic(.Fabs, absOp, ci, "cabs"));

			if (!ci.IsFast)
				return null;
		}

		// Propagate fast-math flags from the existing call to new instructions.
		let realReal = b.CreateFMulFMF(real, real, ci);
		let imagImag = b.CreateFMulFMF(imag, imag, ci);
		return CopyFlags(ci, b.CreateUnaryIntrinsic(.Sqrt, b.CreateFAddFMF(realReal, imagImag, ci), ci, "cabs"));
	}

	/// Use exp{,2}(x * y) for pow(exp{,2}(x), y);
	/// ldexp(1.0, x) for pow(2.0, itofp(x)); exp2(n * x) for pow(2.0 ** n, x);
	/// exp10(x) for pow(10.0, x); exp2(log2(n) * x) for pow(n, x).
	Value ReplacePowWithExp(CallBase pow, FoldingBuilder b)
	{
		let m = pow.Module;
		let baseValue = pow.GetOperand(0);
		let expo = pow.GetOperand(1);
		let ty = pow.mType;

		// Evaluate special cases related to a nested function as the base.
		// pow(exp(x), y) -> exp(x * y)
		// pow(exp2(x), y) -> exp2(x * y)
		// If exp{,2}() is used only once, it is better to fold two transcendental
		// math functions into one.  If used again, exp{,2}() would still have to be
		// called with the original argument, then keep both original transcendental
		// functions.  However, this transformation is only safe with fully relaxed
		// math semantics, since, besides rounding differences, it changes overflow
		// and underflow behavior quite dramatically.  For example:
		//   pow(exp(1000), 0.001) = pow(inf, 0.001) = inf
		// Whereas:
		//   exp(1000 * 0.001) = exp(1)
		// TODO: Loosen the requirement for fully relaxed math semantics.
		// TODO: Handle exp10() when more targets have it available.
		let baseFn = AsCallInst(baseValue);
		if ((baseFn != null) && baseFn.HasOneUse && baseFn.IsFast && pow.IsFast)
		{
			LibFunc libFn = default;

			let calleeFn = baseFn.CalledFunction;
			if ((calleeFn != null) && TargetLibraryInfo.GetLibFunc(calleeFn.Name, out libFn) && IsLibFuncEmittable(m, mLibrary, libFn))
			{
				bool isExp2 = false;
				switch (libFn)
				{
				case .Expf, .Exp, .Expl:
				case .Exp2f, .Exp2, .Exp2l: isExp2 = true;
				default: return null;
				}

				// Create new exp{,2}() with the product as its argument.
				let fMul = b.CreateFMul(baseFn.GetOperand(0), expo, "mul");
				let expFn = baseFn.DoesNotAccessMemory ? b.CreateUnaryIntrinsic(isExp2 ? .Exp2 : .Exp, fMul, .(), mLibrary.GetName(isExp2 ? .Exp2 : .Exp)) :
					isExp2 ? EmitUnaryFloatFnCall(fMul, mLibrary, .Exp2, .Exp2f, .Exp2l, b, baseFn.mAttributes) :
					EmitUnaryFloatFnCall(fMul, mLibrary, .Exp, .Expf, .Expl, b, baseFn.mAttributes);

				// Since the new exp{,2}() is different from the original one, dead code
				// elimination cannot be trusted to remove it, since it may have side
				// effects (e.g., errno).  When the only consumer for the original
				// exp{,2}() is pow(), then it has to be explicitly erased.
				SubstituteInParent(baseFn, expFn);
				return expFn;
			}
		}

		// Evaluate special cases related to a constant base.
		APFloat baseF = default;
		if (!Match(baseValue, m_APFloat(ref baseF)))
			return null;

		let noAttrs = scope AttributeList();

		// Attributes are only meaningful on the original call
		bool useIntrinsic = pow.DoesNotAccessMemory;

		// pow(2.0, itofp(x)) -> ldexp(1.0, x)
		if ((useIntrinsic || !ty.IsVector) && baseF.IsExactlyValue(2.0) && (IsSIToFPInst(expo) || IsUIToFPInst(expo)) &&
			(useIntrinsic || HasFloatFn(m, mLibrary, ty, .Ldexp, .Ldexpf, .Ldexpl)))
		{
			// TODO: Shouldn't really need to depend on getIntToFPVal for intrinsic. Can
			// just directly use the original integer type.
			if (let expoI = GetIntToFPVal(expo, b, mLibrary.IntSize))
			{
				let one = ConstantFP.Get(ty, 1.0);

				if (useIntrinsic)
					return CopyFlags(pow,
						b.CreateIntrinsic(.Ldexp, scope IRType[](ty, expoI.mType), scope Value[](one, expoI), pow, "exp2"));

				return CopyFlags(pow, EmitBinaryFloatFnCall(one, expoI, mLibrary, .Ldexp, .Ldexpf, .Ldexpl, b, noAttrs));
			}
		}

		// pow(2.0 ** n, x) -> exp2(n * x)
		if (HasFloatFn(m, mLibrary, ty, .Exp2, .Exp2f, .Exp2l))
		{
			let baseR = APFloat.One(baseF.mKind) / baseF;
			bool isInteger = baseF.IsInteger;
			bool isReciprocal = baseR.IsInteger;
			let ni = (isReciprocal ? baseR : baseF).ConvertToInteger(64, false, .TowardZero, let isExact);
			if ((isInteger || isReciprocal) && isExact && ni.SGt(1) && ni.IsPowerOf2)
			{
				double n = ni.LogBase2 * (isReciprocal ? -1.0 : 1.0);
				let fMul = b.CreateFMul(expo, ConstantFP.Get(ty, n), "mul");
				if (pow.DoesNotAccessMemory)
					return CopyFlags(pow, b.CreateUnaryIntrinsic(.Exp2, fMul, .(), "exp2"));
				else
					return CopyFlags(pow, EmitUnaryFloatFnCall(fMul, mLibrary, .Exp2, .Exp2f, .Exp2l, b, noAttrs));
			}
		}

		// pow(10.0, x) -> exp10(x)
		if (baseF.IsExactlyValue(10.0) && HasFloatFn(m, mLibrary, ty, .Exp10, .Exp10f, .Exp10l))
		{
			if (pow.DoesNotAccessMemory)
			{
				let newExp10 = b.CreateIntrinsic(.Exp10, scope IRType[](ty), scope Value[](expo), pow, "exp10");
				return CopyFlags(pow, newExp10);
			}

			return CopyFlags(pow, EmitUnaryFloatFnCall(expo, mLibrary, .Exp10, .Exp10f, .Exp10l, b, noAttrs));
		}

		// pow(x, y) -> exp2(log2(x) * y)
		if (pow.HasApproxFunc && pow.HasNoNaNs && (baseF.IsFinite && !baseF.IsZero) && !baseF.IsNegative)
		{
			// pow(1, inf) is defined to be 1 but exp2(log2(1) * inf) evaluates to NaN.
			// Luckily optimizePow has already handled the x == 1 case.

			Value log = null;
			if (ty.mKind == .Float)
				log = ConstantFP.Get(ty, (double)(float)LibM.Log2(baseF.ToDouble()));
			else if (ty.mKind == .Double)
				log = ConstantFP.Get(ty, LibM.Log2(baseF.ToDouble()));

			if (log != null)
			{
				let fMul = b.CreateFMul(log, expo, "mul");
				if (pow.DoesNotAccessMemory)
					return CopyFlags(pow, b.CreateUnaryIntrinsic(.Exp2, fMul, .(), "exp2"));
				else if (HasFloatFn(m, mLibrary, ty, .Exp2, .Exp2f, .Exp2l))
					return CopyFlags(pow, EmitUnaryFloatFnCall(fMul, mLibrary, .Exp2, .Exp2f, .Exp2l, b, noAttrs));
			}
		}

		return null;
	}

	/// Use square root in place of pow(x, +/-0.5).
	Value ReplacePowWithSqrt(CallBase pow, FoldingBuilder b)
	{
		Value sqrt = null;
		let baseValue = pow.GetOperand(0);
		let expo = pow.GetOperand(1);
		let mod = pow.Module;
		let ty = pow.mType;

		APFloat expoF = default;
		if (!Match(expo, m_APFloat(ref expoF)) || (!expoF.IsExactlyValue(0.5) && !expoF.IsExactlyValue(-0.5)))
			return null;

		// Converting pow(X, -0.5) to 1/sqrt(X) may introduce an extra rounding step,
		// so that requires fast-math-flags (afn or reassoc).
		if (expoF.IsNegative && (!pow.HasApproxFunc && !pow.HasAllowReassoc))
			return null;

		// If we have a pow() library call (accesses memory) and we can't guarantee
		// that the base is not an infinity, give up:
		// pow(-Inf, 0.5) is optionally required to have a result of +Inf (not setting
		// errno), but sqrt(-Inf) is required by various standards to set errno.
		if (!pow.DoesNotAccessMemory && !pow.HasNoInfs &&
			!ValueTracking.IsKnownNeverInfinity(baseValue, SimplifyQuery(mLayout, mLibrary, mTree, mAssumptions, pow, true, true, mDomConditions)))
			return null;

		sqrt = GetSqrtCall(baseValue, scope AttributeList(), pow.DoesNotAccessMemory, mod, b, mLibrary);
		if (sqrt == null)
			return null;

		// Handle signed zero base by expanding to fabs(sqrt(x)).
		if (!pow.HasNoSignedZeros)
			sqrt = b.CreateUnaryIntrinsic(.Fabs, sqrt, .(), "abs");

		sqrt = CopyFlags(pow, sqrt);

		// Handle non finite base by expanding to
		// (x == -infinity ? +infinity : sqrt(x)).
		if (!pow.HasNoInfs)
		{
			let posInf = ConstantFP.Infinity(ty);
			let negInf = ConstantFP.Infinity(ty, true);
			let fCmp = b.CreateFCmpOEQ(baseValue, negInf, "isinf");
			sqrt = b.CreateSelect(fCmp, posInf, sqrt);
		}

		// If the exponent is negative, then get the reciprocal.
		if (expoF.IsNegative)
			sqrt = b.CreateFDiv(ConstantFP.Get(ty, 1.0), sqrt, "reciprocal");

		return sqrt;
	}

	Value OptimizePow(CallBase pow, FoldingBuilder b)
	{
		let baseValue = pow.GetOperand(0);
		let expo = pow.GetOperand(1);
		let callee = pow.CalledFunction;
		let name = callee.Name;
		let ty = pow.mType;
		let m = pow.Module;
		bool allowApprox = pow.HasApproxFunc;

		// Propagate the math semantics from the call to any created instructions.
		let guard = scope FastMathFlagGuard(b);
		b.mFastMath = pow.FastMathFlags.mFlags;

		// Evaluate special cases related to the base.
		// pow(1.0, x) -> 1.0
		if (Match(baseValue, m_FPOne()))
			return baseValue;

		if (let exp = ReplacePowWithExp(pow, b))
			return exp;

		// Evaluate special cases related to the exponent.
		// pow(x, -1.0) -> 1.0 / x
		if (Match(expo, m_SpecificFP(-1.0)))
			return b.CreateFDiv(ConstantFP.Get(ty, 1.0), baseValue, "reciprocal");

		// pow(x, +/-0.0) -> 1.0
		if (Match(expo, m_AnyZeroFP()))
			return ConstantFP.Get(ty, 1.0);

		// pow(x, 1.0) -> x
		if (Match(expo, m_FPOne()))
			return baseValue;

		// pow(x, 2.0) -> x * x
		if (Match(expo, m_SpecificFP(2.0)))
			return b.CreateFMul(baseValue, baseValue, "square");

		if (let sqrt = ReplacePowWithSqrt(pow, b))
			return sqrt;

		// If we can approximate pow:
		// pow(x, n) -> powi(x, n) * sqrt(x) if n has exactly a 0.5 fraction
		// pow(x, n) -> powi(x, n) if n is a constant signed integer value
		APFloat expoF = default;
		if (allowApprox && Match(expo, m_APFloat(ref expoF)) && !expoF.IsExactlyValue(0.5) && !expoF.IsExactlyValue(-0.5))
		{
			let expoA = expoF.Abs();
			var expoI = expoF;
			Value sqrt = null;
			if (!expoA.IsInteger)
			{
				var expo2 = expoA;
				// To check if ExpoA is an integer + 0.5, we add it to itself. If there
				// is no floating point exception and the result is an integer, then
				// ExpoA == integer + 0.5
				if (expo2.AddStatus(expoA, .NearestTiesToEven) != .OK)
					return null;

				if (!expo2.IsInteger)
					return null;

				if (expoI.RoundToIntegralStatus(.TowardNegative) != .Inexact)
					return null;
				if (!expoI.IsInteger)
					return null;
				expoF = expoI;

				sqrt = GetSqrtCall(baseValue, scope AttributeList(), pow.DoesNotAccessMemory, m, b, mLibrary);
				if (sqrt == null)
					return null;
			}

			// 0.5 fraction is now optionally handled.
			// Do pow -> powi for remaining integer exponent
			let intExpo = expoF.ConvertToInteger(mLibrary.IntSize, false, .TowardZero, let isExact);
			if (expoF.IsInteger && isExact)
			{
				let powI = CopyFlags(pow,
					CreatePowWithIntegerExponent(baseValue, ConstantInt.Get(b.mContext.GetInt(mLibrary.IntSize), intExpo), m, b));

				if ((powI != null) && (sqrt != null))
					return b.CreateFMul(powI, sqrt);

				return powI;
			}
		}

		// powf(x, itofp(y)) -> powi(x, y)
		if (allowApprox && (IsSIToFPInst(expo) || IsUIToFPInst(expo)))
		{
			if (let expoI = GetIntToFPVal(expo, b, mLibrary.IntSize))
				return CopyFlags(pow, CreatePowWithIntegerExponent(baseValue, expoI, m, b));
		}

		// Shrink pow() to powf() if the arguments are single precision,
		// unless the result is expected to be double precision.
		if (mUnsafeFPShrink && (name == mLibrary.GetName(.Pow)) && HasFloatVersion(m, name))
		{
			if (let shrunk = OptimizeBinaryDoubleFP(pow, b, mLibrary, true))
				return shrunk;
		}

		return null;
	}

	Value OptimizeExp2(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		let name = callee.Name;
		Value ret = null;
		if (mUnsafeFPShrink && (name == mLibrary.GetName(.Exp2)) && HasFloatVersion(m, name))
			ret = OptimizeUnaryDoubleFP(ci, b, mLibrary, true);

		// If we have an llvm.exp2 intrinsic, emit the llvm.ldexp intrinsic. If we
		// have the libcall, emit the libcall.
		//
		// TODO: In principle we should be able to just always use the intrinsic for
		// any doesNotAccessMemory callsite.
		bool useIntrinsic = callee.IsIntrinsic;
		// Bail out for vectors because the code below only expects scalars.
		let ty = ci.mType;
		if (!useIntrinsic && ty.IsVector)
			return ret;

		// exp2(sitofp(x)) -> ldexp(1.0, sext(x))  if sizeof(x) <= IntSize
		// exp2(uitofp(x)) -> ldexp(1.0, zext(x))  if sizeof(x) < IntSize
		let op = ci.GetOperand(0);
		if ((IsSIToFPInst(op) || IsUIToFPInst(op)) && (useIntrinsic || HasFloatFn(m, mLibrary, ty, .Ldexp, .Ldexpf, .Ldexpl)))
		{
			if (let exp = GetIntToFPVal(op, b, mLibrary.IntSize))
			{
				let one = ConstantFP.Get(ty, 1.0);

				if (useIntrinsic)
					return CopyFlags(ci, b.CreateIntrinsic(.Ldexp, scope IRType[](ty, exp.mType), scope Value[](one, exp), ci));

				let guard = scope FastMathFlagGuard(b);
				b.mFastMath = ci.FastMathFlags.mFlags;
				return CopyFlags(ci, EmitBinaryFloatFnCall(one, exp, mLibrary, .Ldexp, .Ldexpf, .Ldexpl, b, scope AttributeList()));
			}
		}

		return ret;
	}

	Value OptimizeFMinFMax(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;

		// If we can shrink the call to a float function rather than a double
		// function, do that first.
		let callee = ci.CalledFunction;
		let name = callee.Name;
		if (((name == "fmin") || (name == "fmax")) && HasFloatVersion(m, name))
		{
			if (let ret = OptimizeBinaryDoubleFP(ci, b, mLibrary))
				return ret;
		}

		// The LLVM intrinsics minnum/maxnum correspond to fmin/fmax. Canonicalize to
		// the intrinsics for improved optimization (for example, vectorization).
		// No-signed-zeros is implied by the definitions of fmax/fmin themselves.
		// From the C standard draft WG14/N1256:
		// "Ideally, fmax would be sensitive to the sign of zero, for example
		// fmax(-0.0, +0.0) would return +0; however, implementation in software
		// might be impractical."
		let fmf = ci.mFlags | .NoSignedZeros;

		IntrinsicID iid = callee.Name.StartsWith("fmin") ? .Minnum : .Maxnum;
		return CopyFlags(ci, b.CreateBinaryIntrinsic(iid, ci.GetOperand(0), ci.GetOperand(1), fmf));
	}

	Value OptimizeFMinimumnumFMaximumnum(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;

		// If we can shrink the call to a float function rather than a double
		// function, do that first.
		let callee = ci.CalledFunction;
		let name = callee.Name;
		if (((name == "fminimum_num") || (name == "fmaximum_num")) && HasFloatVersion(m, name))
		{
			if (let ret = OptimizeBinaryDoubleFP(ci, b, mLibrary))
				return ret;
		}

		// The new fminimum_num/fmaximum_num functions, unlike fmin/fmax, *are*
		// sensitive to the sign of zero, so we don't change the fast-math flags like
		// we did for those.
		IntrinsicID iid = callee.Name.StartsWith("fminimum_num") ? .Minimumnum : .Maximumnum;
		return CopyFlags(ci, b.CreateBinaryIntrinsic(iid, ci.GetOperand(0), ci.GetOperand(1), ci));
	}

	Value OptimizeLog(CallBase log, FoldingBuilder b)
	{
		let logFn = log.CalledFunction;
		let logNm = logFn.Name;
		IntrinsicID logID = logFn.IntrinsicID;
		let mod = log.Module;
		let ty = log.mType;

		if (mUnsafeFPShrink && HasFloatVersion(mod, logNm))
		{
			if (let ret = OptimizeUnaryDoubleFP(log, b, mLibrary, true))
				return ret;
		}

		LibFunc logLb = default;
		LibFunc expLb = default;
		LibFunc exp2Lb = default;
		LibFunc exp10Lb = default;
		LibFunc powLb = default;

		// This is only applicable to log(), log2(), log10().
		if (TargetLibraryInfo.GetLibFunc(logNm, out logLb))
		{
			switch (logLb)
			{
			case .Logf:
				logID = .Log;
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
				powLb = .Powf;
			case .Log:
				logID = .Log;
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
				powLb = .Pow;
			case .Logl:
				logID = .Log;
				expLb = .Expl;
				exp2Lb = .Exp2l;
				exp10Lb = .Exp10l;
				powLb = .Powl;
			case .Log2f:
				logID = .Log2;
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
				powLb = .Powf;
			case .Log2:
				logID = .Log2;
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
				powLb = .Pow;
			case .Log2l:
				logID = .Log2;
				expLb = .Expl;
				exp2Lb = .Exp2l;
				exp10Lb = .Exp10l;
				powLb = .Powl;
			case .Log10f:
				logID = .Log10;
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
				powLb = .Powf;
			case .Log10:
				logID = .Log10;
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
				powLb = .Pow;
			case .Log10l:
				logID = .Log10;
				expLb = .Expl;
				exp2Lb = .Exp2l;
				exp10Lb = .Exp10l;
				powLb = .Powl;
			default:
				return null;
			}

			// Convert libcall to intrinsic if the value is known > 0.
			bool isKnownNoErrno = log.HasNoNaNs && log.HasNoInfs;
			if (!isKnownNoErrno)
			{
				let sq = SimplifyQuery(mLayout, mLibrary, mTree, mAssumptions, log, true, true, mDomConditions);
				let known = ValueTracking.ComputeKnownFPClass(log.GetOperand(0), KnownFPClass.cOrderedLessThanZeroMask | .Subnormal, sq);
				let f = log.mParent.mFunc;
				let fltSem = ty.ScalarType.FloatKind;
				isKnownNoErrno = known.CannotBeOrderedLessThanZero && known.IsKnownNeverLogicalZero(f.GetDenormalMode(fltSem));
			}
			if (isKnownNoErrno)
			{
				let newLog = b.CreateUnaryIntrinsic(logID, log.GetOperand(0), log);
				newLog.CopyMetadata(log);
				return CopyFlags(log, newLog);
			}
		}
		else if ((logID == .Log) || (logID == .Log2) || (logID == .Log10))
		{
			if (ty.ScalarType.mKind == .Float)
			{
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
				powLb = .Powf;
			}
			else if (ty.ScalarType.mKind == .Double)
			{
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
				powLb = .Pow;
			}
			else
				return null;
		}
		else
			return null;

		// The earlier call must also be 'fast' in order to do these transforms.
		let arg = AsCallInst(log.GetOperand(0));
		if (!log.IsFast || (arg == null) || !arg.IsFast || !arg.HasOneUse)
			return null;

		let guard = scope FastMathFlagGuard(b);
		b.mFastMath = .FastMath;

		IntrinsicID argID = arg.IntrinsicID;
		mLibrary.GetLibFunc(arg, let argLb);

		// log(pow(x,y)) -> y*log(x)
		let noAttrs = scope AttributeList();
		if ((argLb == powLb) || (argID == .Pow) || (argID == .Powi))
		{
			let logX = log.DoesNotAccessMemory ? b.CreateUnaryIntrinsic(logID, arg.GetOperand(0), .(), "log") :
				EmitUnaryFloatFnCall(arg.GetOperand(0), mLibrary, logNm, b, noAttrs);
			var y = arg.GetOperand(1);
			// Cast exponent to FP if integer.
			if (argID == .Powi)
				y = b.CreateSIToFP(y, ty, "cast");
			let mulY = b.CreateFMul(y, logX, "mul");
			// Since pow() may have side effects, e.g. errno,
			// dead code elimination may not be trusted to remove it.
			SubstituteInParent(arg, mulY);
			return mulY;
		}

		// log(exp{,2,10}(y)) -> y*log({e,2,10})
		// TODO: There is no exp10() intrinsic yet.
		if ((argLb == expLb) || (argLb == exp2Lb) || (argLb == exp10Lb) || (argID == .Exp) || (argID == .Exp2))
		{
			Constant eul = null;
			if ((argLb == expLb) || (argID == .Exp))
			{
				// FIXME: Add more precise value of e for long double.
				eul = ConstantFP.Get(log.mType, Math.E_d);
			}
			else if ((argLb == exp2Lb) || (argID == .Exp2))
				eul = ConstantFP.Get(log.mType, 2.0);
			else
				eul = ConstantFP.Get(log.mType, 10.0);
			let logE = log.DoesNotAccessMemory ? b.CreateUnaryIntrinsic(logID, eul, .(), "log") :
				EmitUnaryFloatFnCall(eul, mLibrary, logNm, b, noAttrs);
			let mulY = b.CreateFMul(arg.GetOperand(0), logE, "mul");
			// Since exp() may have side effects, e.g. errno,
			// dead code elimination may not be trusted to remove it.
			SubstituteInParent(arg, mulY);
			return mulY;
		}

		return null;
	}

	// sqrt(exp(X)) -> exp(X * 0.5)
	Value MergeSqrtToExp(CallBase ci, FoldingBuilder b)
	{
		if (!ci.HasAllowReassoc)
			return null;

		let sqrtFn = ci.CalledFunction;
		let arg = AsCallInst(ci.GetOperand(0));
		if ((arg == null) || !arg.HasAllowReassoc || !arg.HasOneUse)
			return null;
		IntrinsicID argID = arg.IntrinsicID;
		mLibrary.GetLibFunc(arg, let argLb);

		LibFunc sqrtLb = default;
		LibFunc expLb = default;
		LibFunc exp2Lb = default;
		LibFunc exp10Lb = default;

		if (TargetLibraryInfo.GetLibFunc(sqrtFn.Name, out sqrtLb))
		{
			switch (sqrtLb)
			{
			case .Sqrtf:
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
			case .Sqrt:
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
			case .Sqrtl:
				expLb = .Expl;
				exp2Lb = .Exp2l;
				exp10Lb = .Exp10l;
			default:
				return null;
			}
		}
		else if (sqrtFn.IntrinsicID == .Sqrt)
		{
			if (ci.mType.ScalarType.mKind == .Float)
			{
				expLb = .Expf;
				exp2Lb = .Exp2f;
				exp10Lb = .Exp10f;
			}
			else if (ci.mType.ScalarType.mKind == .Double)
			{
				expLb = .Exp;
				exp2Lb = .Exp2;
				exp10Lb = .Exp10;
			}
			else
				return null;
		}
		else
			return null;

		if ((argLb != expLb) && (argLb != exp2Lb) && (argLb != exp10Lb) && (argID != .Exp) && (argID != .Exp2))
			return null;

		let guard = scope InsertPointGuard(b);
		b.SetInsertPoint(arg);
		let expOperand = arg.GetOperand(0);
		let fMul = b.CreateFMulFMF(expOperand, ConstantFP.Get(expOperand.mType, 0.5), ci, "merged.sqrt");

		arg.SetOperand(0, fMul);
		return arg;
	}

	Value OptimizeSqrt(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		Value ret = null;
		// TODO: Once we have a way (other than checking for the existince of the
		// libcall) to tell whether our target can lower @llvm.sqrt, relax the
		// condition below.
		if (IsLibFuncEmittable(m, mLibrary, .Sqrtf) && ((callee.Name == "sqrt") || (callee.IntrinsicID == .Sqrt)))
			ret = OptimizeUnaryDoubleFP(ci, b, mLibrary, true);

		if (let opt = MergeSqrtToExp(ci, b))
			return opt;

		if (!ci.IsFast)
			return ret;

		let inst = ci.GetOperand(0) as Instruction;
		if ((inst == null) || (inst.mOpcode != .FMul) || !inst.IsFast)
			return ret;

		// We're looking for a repeated factor in a multiplication tree,
		// so we can do this fold: sqrt(x * x) -> fabs(x);
		// or this fold: sqrt((x * x) * y) -> fabs(x) * sqrt(y).
		let op0 = inst.GetOperand(0);
		let op1 = inst.GetOperand(1);
		Value repeatOp = null;
		Value otherOp = null;
		if (op0 == op1)
		{
			// Simple match: the operands of the multiply are identical.
			repeatOp = op0;
		}
		else
		{
			// Look for a more complicated pattern: one of the operands is itself
			// a multiply, so search for a common factor in that multiply.
			// Note: We don't bother looking any deeper than this first level or for
			// variations of this pattern because instcombine's visitFMUL and/or the
			// reassociation pass should give us this form.
			Value mulOp = null;
			if (Match(op0, m_FMul(m_Value(ref mulOp), m_Deferred(ref mulOp))) && ((Instruction)op0).IsFast)
			{
				// Pattern: sqrt((x * x) * z)
				repeatOp = mulOp;
				otherOp = op1;
			}
			else if (Match(op1, m_FMul(m_Value(ref mulOp), m_Deferred(ref mulOp))) && ((Instruction)op1).IsFast)
			{
				// Pattern: sqrt(z * (x * x))
				repeatOp = mulOp;
				otherOp = op0;
			}
		}
		if (repeatOp == null)
			return ret;

		// Fast math flags for any created instructions should match the sqrt
		// and multiply.
		// If we found a repeated factor, hoist it out of the square root and
		// replace it with the fabs of that factor.
		let fabsCall = b.CreateUnaryIntrinsic(.Fabs, repeatOp, inst, "fabs");
		if (otherOp != null)
		{
			// If we found a non-repeated factor, we still need to get its square
			// root. We then multiply that by the value that was simplified out
			// of the square root calculation.
			let sqrtCall = b.CreateUnaryIntrinsic(.Sqrt, otherOp, inst, "sqrt");
			return CopyFlags(ci, b.CreateFMulFMF(fabsCall, sqrtCall, inst));
		}
		return CopyFlags(ci, fabsCall);
	}

	Value OptimizeFMod(CallBase ci, FoldingBuilder b)
	{
		// fmod(x,y) can set errno if y == 0 or x == +/-inf, and returns Nan in those
		// case. If we know those do not happen, then we can convert the fmod into
		// frem.
		bool isNoNan = ci.HasNoNaNs;
		if (!isNoNan)
		{
			let sq = SimplifyQuery(mLayout, mLibrary, mTree, mAssumptions, ci, true, true, mDomConditions);
			let known0 = ValueTracking.ComputeKnownFPClass(ci.GetOperand(0), .Inf, sq);
			if (known0.IsKnownNeverInfinity)
			{
				let known1 = ValueTracking.ComputeKnownFPClass(ci.GetOperand(1), .Zero | .Subnormal, sq);
				let f = ci.mParent.mFunc;
				let fltSem = ci.mType.ScalarType.FloatKind;
				isNoNan = known1.IsKnownNeverLogicalZero(f.GetDenormalMode(fltSem));
			}
		}

		if (isNoNan)
		{
			let fRem = b.CreateFRemFMF(ci.GetOperand(0), ci.GetOperand(1), ci);
			if (let fRemI = fRem as Instruction)
				fRemI.SetHasNoNaNs();
			return fRem;
		}
		return null;
	}

	Value OptimizeTrigInversionPairs(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		Value ret = null;
		let name = callee.Name;
		if (mUnsafeFPShrink && ((name == "tan") || (name == "atanh") || (name == "sinh") || (name == "cosh") || (name == "asinh")) &&
			HasFloatVersion(m, name))
			ret = OptimizeUnaryDoubleFP(ci, b, mLibrary, true);

		let op1 = ci.GetOperand(0);
		let opC = AsCallInst(op1);
		if (opC == null)
			return ret;

		// Both calls must be 'fast' in order to remove them.
		if (!ci.IsFast || !opC.IsFast)
			return ret;

		// tan(atan(x)) -> x
		// atanh(tanh(x)) -> x
		// sinh(asinh(x)) -> x
		// asinh(sinh(x)) -> x
		// cosh(acosh(x)) -> x
		LibFunc func = default;
		let f = opC.CalledFunction;
		if ((f != null) && TargetLibraryInfo.GetLibFunc(f.Name, out func) && IsLibFuncEmittable(m, mLibrary, func))
		{
			LibFunc inverseFunc;
			switch (callee.Name)
			{
			case "tan": inverseFunc = .Atan;
			case "atanh": inverseFunc = .Tanh;
			case "sinh": inverseFunc = .Asinh;
			case "cosh": inverseFunc = .Acosh;
			case "tanf": inverseFunc = .Atanf;
			case "atanhf": inverseFunc = .Tanhf;
			case "sinhf": inverseFunc = .Asinhf;
			case "coshf": inverseFunc = .Acoshf;
			case "tanl": inverseFunc = .Atanl;
			case "atanhl": inverseFunc = .Tanhl;
			case "sinhl": inverseFunc = .Asinhl;
			case "coshl": inverseFunc = .Acoshl;
			case "asinh": inverseFunc = .Sinh;
			case "asinhf": inverseFunc = .Sinhf;
			case "asinhl": inverseFunc = .Sinhl;
			default: return ret;
			}
			if (func == inverseFunc)
				ret = opC.GetOperand(0);
		}
		return ret;
	}

	Value OptimizeSymmetric(CallBase ci, LibFunc func, FoldingBuilder b)
	{
		switch (func)
		{
		case .Cos, .Cosf, .Cosl:
			return OptimizeSymmetricCall(ci, true, b);
		case .Sin, .Sinf, .Sinl, .Tan, .Tanf, .Tanl, .Erf, .Erff, .Erfl:
			return OptimizeSymmetricCall(ci, false, b);
		default:
			return null;
		}
	}

	Value OptimizeSinCosPi(CallBase ci, bool isSin, FoldingBuilder b)
	{
		// Make sure the prototype is as expected, otherwise the rest of the
		// function is probably invalid and likely to abort.
		if (!IsTrigLibCall(ci))
			return null;

		let arg = ci.GetOperand(0);
		if ((arg is ConstantData) || (arg is UndefValue))
			return null;

		let sinCalls = scope List<CallBase>();
		let cosCalls = scope List<CallBase>();
		let sinCosCalls = scope List<CallBase>();

		bool isFloat = (arg.mType.mKind == .Float);

		// Look for all compatible sinpi, cospi and sincospi calls with the same
		// argument. If there are enough (in some sense) we can make the
		// substitution.
		let f = ci.Func;
		for (let u in arg.Users)
			ClassifyArgUse(u, f, isFloat, sinCalls, cosCalls, sinCosCalls);

		// It's only worthwhile if both sinpi and cospi are actually used.
		if (sinCalls.IsEmpty || cosCalls.IsEmpty)
			return null;

		Value sin = null;
		Value cos = null;
		Value sinCos = null;
		if (!InsertSinCosCall(b, ci.CalledFunction, arg, isFloat, ref sin, ref cos, ref sinCos, mLibrary))
			return null;

		void ReplaceTrigInsts(List<CallBase> calls, Value res)
		{
			for (let c in calls)
				ReplaceAllUsesWith(c, res);
		}

		ReplaceTrigInsts(sinCalls, sin);
		ReplaceTrigInsts(cosCalls, cos);
		ReplaceTrigInsts(sinCosCalls, sinCos);

		return isSin ? sin : cos;
	}

	void ClassifyArgUse(Value val, IRFunction f, bool isFloat, List<CallBase> sinCalls, List<CallBase> cosCalls, List<CallBase> sinCosCalls)
	{
		let ci = AsCallInst(val);
		if ((ci == null) || !ci.HasUses)
			return;

		// Don't consider calls in other functions.
		if (ci.Func != f)
			return;

		let m = ci.Module;
		let callee = ci.CalledFunction;
		LibFunc func = default;
		if ((callee == null) || !mLibrary.GetLibFunc(callee, out func) || !IsLibFuncEmittable(m, mLibrary, func) || !IsTrigLibCall(ci))
			return;

		if (isFloat)
		{
			if (func == .Sinpif)
				sinCalls.Add(ci);
			else if (func == .Cospif)
				cosCalls.Add(ci);
			else if (func == .SincospifStret)
				sinCosCalls.Add(ci);
		}
		else
		{
			if (func == .Sinpi)
				sinCalls.Add(ci);
			else if (func == .Cospi)
				cosCalls.Add(ci);
			else if (func == .SincospiStret)
				sinCosCalls.Add(ci);
		}
	}

	/// Constant folds remquo
	Value OptimizeRemquo(CallBase ci, FoldingBuilder b)
	{
		APFloat x = default;
		APFloat y = default;
		if (!Match(ci.GetOperand(0), m_APFloat(ref x)) || !Match(ci.GetOperand(1), m_APFloat(ref y)))
			return null;

		var quot = x;
		var status = quot.DivStatus(y, .NearestTiesToEven);
		if ((status != .OK) && (status != .Inexact))
			return null;
		var rem = x;
		if (rem.RemainderStatus(y) != .OK)
			return null;

		// TODO: We can only keep at least the three of the last bits of x/y
		int intBW = mLibrary.IntSize;
		if (!quot.IsFinite)
			return null;
		if (!(quot.RoundToIntegral(.NearestTiesToEven).ToInt(intBW, true) case .Ok(let quotInt)))
			return null;

		b.CreateAlignedStore(ConstantInt.Get(b.mContext.GetInt(intBW), quotInt), ci.GetOperand(2),
			ci.mAttributes.GetParam(2)?.Get(.Alignment)?.mInt ?? 0);
		return ConstantFP.Get(ci.mType, rem);
	}

	/// Constant folds fdim
	Value OptimizeFdim(CallBase ci, FoldingBuilder b)
	{
		// Cannot perform the fold unless the call has attribute memory(none)
		if (!ci.DoesNotAccessMemory)
			return null;

		// TODO : Handle undef values
		// Propagate poison if any
		if (ci.GetOperand(0) is PoisonValue)
			return ci.GetOperand(0);
		if (ci.GetOperand(1) is PoisonValue)
			return ci.GetOperand(1);

		APFloat x = default;
		APFloat y = default;
		// Check if both values are constants
		if (!Match(ci.GetOperand(0), m_APFloat(ref x)) || !Match(ci.GetOperand(1), m_APFloat(ref y)))
			return null;

		var difference = x;
		difference.SubStatus(y, .NearestTiesToEven);

		let maxVal = APFloat.Maximum(difference, APFloat.Zero(ci.mType.FloatKind));
		return ConstantFP.Get(ci.mType, maxVal);
	}

	// Integer Library Call Optimizations
	Value OptimizeFFS(CallBase ci, FoldingBuilder b)
	{
		// All variants of ffs return int which need not be 32 bits wide.
		// ffs{,l,ll}(x) -> x != 0 ? (int)llvm.cttz(x)+1 : 0
		let retType = ci.mType;
		let op = ci.GetOperand(0);
		let argType = op.mType;
		Value v = b.CreateIntrinsic(.Cttz, scope IRType[](argType), scope Value[](op, b.mContext.GetBool(true)), .(), "cttz");
		v = b.CreateAdd(v, ConstantInt.Get(v.mType, 1));
		v = b.CreateIntCast(v, retType, false);

		let cond = b.CreateICmpNE(op, Constant.NullValue(argType));
		return b.CreateSelect(cond, v, ConstantInt.Get(retType, 0));
	}

	Value OptimizeFls(CallBase ci, FoldingBuilder b)
	{
		// All variants of fls return int which need not be 32 bits wide.
		// fls{,l,ll}(x) -> (int)(sizeInBits(x) - llvm.ctlz(x, false))
		let op = ci.GetOperand(0);
		let argType = op.mType;
		Value v = b.CreateIntrinsic(.Ctlz, scope IRType[](argType), scope Value[](op, b.mContext.GetBool(false)), .(), "ctlz");
		v = b.CreateSub(ConstantInt.Get(v.mType, (uint64)argType.BitWidth), v);
		return b.CreateIntCast(v, ci.mType, false);
	}

	Value OptimizeAbs(CallBase ci, FoldingBuilder b)
	{
		// abs(x) -> x <s 0 ? -x : x
		// The negation has 'nsw' because abs of INT_MIN is undefined.
		let x = ci.GetOperand(0);
		let isNeg = b.CreateIsNeg(x);
		let negX = b.CreateNSWNeg(x, "neg");
		return b.CreateSelect(isNeg, negX, x);
	}

	Value OptimizeIsDigit(CallBase ci, FoldingBuilder b)
	{
		// isdigit(c) -> (c-'0') <u 10
		var op = ci.GetOperand(0);
		let argType = op.mType;
		op = b.CreateSub(op, ConstantInt.Get(argType, (uint64)'0'), "isdigittmp");
		op = b.CreateICmpULT(op, ConstantInt.Get(argType, 10), "isdigit");
		return b.CreateZExt(op, ci.mType);
	}

	Value OptimizeIsAscii(CallBase ci, FoldingBuilder b)
	{
		// isascii(c) -> c <u 128
		var op = ci.GetOperand(0);
		let argType = op.mType;
		op = b.CreateICmpULT(op, ConstantInt.Get(argType, 128), "isascii");
		return b.CreateZExt(op, ci.mType);
	}

	Value OptimizeToAscii(CallBase ci, FoldingBuilder b)
	{
		// toascii(c) -> c & 0x7f
		return b.CreateAnd(ci.GetOperand(0), ConstantInt.Get(ci.mType, 0x7F));
	}

	// Fold calls to atoi, atol, and atoll.
	Value OptimizeAtoi(CallBase ci, FoldingBuilder b)
	{
		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref str))
			return null;

		return ConvertStrToInt(ci, str, null, 10, true, b);
	}

	// Fold calls to strtol, strtoll, strtoul, and strtoull.
	Value OptimizeStrToInt(CallBase ci, FoldingBuilder b, bool asSigned)
	{
		var endPtr = ci.GetOperand(1);
		if (endPtr is ConstantPointerNull)
		{
			// With a null EndPtr, this function won't capture the main argument.
			// It would be readonly too, except that it still may write to errno.
			ci.AddParamAttr(0, .Captures);
			endPtr = null;
		}
		else if (!ValueTracking.IsKnownNonZero(endPtr, SimplifyQuery(mLayout)))
			return null;

		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref str))
			return null;

		if (let cInt = ci.GetOperand(2) as ConstantInt)
			return ConvertStrToInt(ci, str, endPtr, (uint64)cInt.SExtValue, asSigned, b);

		return null;
	}

	// Formatting and IO Library Call Optimizations
	Value OptimizeErrorReporting(CallBase ci, FoldingBuilder b, int streamArg = -1)
	{
		let callee = ci.CalledFunction;

		// Error reporting calls should be cold, mark them as such.
		// This applies even to non-builtin calls: it is only a hint and applies to
		// functions that the frontend might not understand as builtins.
		// This heuristic was suggested in:
		// Improving Static Branch Prediction in a Compiler
		// Brian L. Deitrich, Ben-Chung Cheng, Wen-mei W. Hwu
		// Proceedings of PACT'98, Oct. 1998, IEEE
		if (!ci.HasFnAttr(.Cold) && IsReportingError(callee, ci, streamArg))
			ci.AddFnAttr(.Cold);

		return null;
	}

	Value OptimizePrintFString(CallBase ci, FoldingBuilder b)
	{
		// Check for a fixed format string.
		StringView formatStr = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref formatStr))
			return null;

		// Empty format string -> noop.
		if (formatStr.IsEmpty)
		{
			// Tolerate printf's declared void.
			return (!ci.HasUses) ? (Value)ci : ConstantInt.Get(ci.mType, 0);
		}

		// Do not do any of the following transformations if the printf return value
		// is used, in general the printf return value is not compatible with either
		// putchar() or puts().
		if (ci.HasUses)
			return null;

		let intTy = ci.mType;
		// printf("x") -> putchar('x'), even for "%" and "%%".
		if ((formatStr.Length == 1) || (formatStr == "%%"))
		{
			// Convert the character to unsigned char before passing it to putchar
			// to avoid host-specific sign extension in the IR.  Putchar converts
			// it to unsigned char regardless.
			let intChar = ConstantInt.Get(intTy, (uint64)((uint8)formatStr[0]));
			return CopyFlags(ci, EmitPutChar(intChar, b, mLibrary));
		}

		// Try to remove call or emit putchar/puts.
		if ((formatStr == "%s") && (ci.mNumArgs > 1))
		{
			StringView operandStr = .();
			if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref operandStr))
				return null;
			// printf("%s", "") --> NOP
			if (operandStr.IsEmpty)
				return (Value)ci;
			// printf("%s", "a") --> putchar('a')
			if (operandStr.Length == 1)
			{
				// Convert the character to unsigned char before passing it to putchar
				// to avoid host-specific sign extension in the IR.  Putchar converts
				// it to unsigned char regardless.
				let intChar = ConstantInt.Get(intTy, (uint64)((uint8)operandStr[0]));
				return CopyFlags(ci, EmitPutChar(intChar, b, mLibrary));
			}
			// printf("%s", str"\n") --> puts(str)
			if (operandStr[operandStr.Length - 1] == '\n')
			{
				operandStr = operandStr.Substring(0, operandStr.Length - 1);
				let gv = b.CreateGlobalString(operandStr, "str");
				return CopyFlags(ci, EmitPutS(gv, b, mLibrary));
			}
			return null;
		}

		// printf("foo\n") --> puts("foo")
		if ((formatStr[formatStr.Length - 1] == '\n') && !formatStr.Contains('%'))
		{
			// No format characters.
			// Create a string literal with no \n on it.  We expect the constant merge
			// pass to be run after this pass, to merge duplicate strings.
			formatStr = formatStr.Substring(0, formatStr.Length - 1);
			let gv = b.CreateGlobalString(formatStr, "str");
			return CopyFlags(ci, EmitPutS(gv, b, mLibrary));
		}

		// Optimize specific format strings.
		// printf("%c", chr) --> putchar(chr)
		if ((formatStr == "%c") && (ci.mNumArgs > 1) && ci.GetOperand(1).mType.IsInteger)
		{
			// Convert the argument to the type expected by putchar, i.e., int, which
			// need not be 32 bits wide but which is the same as printf's return type.
			let intChar = b.CreateIntCast(ci.GetOperand(1), intTy, false);
			return CopyFlags(ci, EmitPutChar(intChar, b, mLibrary));
		}

		// printf("%s\n", str) --> puts(str)
		if ((formatStr == "%s\n") && (ci.mNumArgs > 1) && ci.GetOperand(1).mType.IsPointer)
			return CopyFlags(ci, EmitPutS(ci.GetOperand(1), b, mLibrary));
		return null;
	}

	Value OptimizePrintF(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		let ft = callee.mValueType;
		if (let v = OptimizePrintFString(ci, b))
			return v;

		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);

		// printf(format, ...) -> iprintf(format, ...) if no floating point
		// arguments.
		if (IsLibFuncEmittable(m, mLibrary, .Iprintf) && !CallHasFloatingPointArgument(ci))
		{
			let iPrintFFn = GetOrInsertLibFunc(m, mLibrary, .Iprintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(iPrintFFn);
			b.Insert(new_);
			return new_;
		}

		// printf(format, ...) -> __small_printf(format, ...) if no 128-bit floating point
		// arguments.
		if (IsLibFuncEmittable(m, mLibrary, .SmallPrintf) && !CallHasFP128Argument(ci))
		{
			let smallPrintFFn = GetOrInsertLibFunc(m, mLibrary, .SmallPrintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(smallPrintFFn);
			b.Insert(new_);
			return new_;
		}

		return null;
	}

	Value OptimizeSPrintFString(CallBase ci, FoldingBuilder b)
	{
		// Check for a fixed format string.
		StringView formatStr = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref formatStr))
			return null;

		// If we just have a format string (nothing else crazy) transform it.
		let dest = ci.GetOperand(0);
		if (ci.mNumArgs == 2)
		{
			// Make sure there's no % in the constant array.  We could try to handle
			// %% -> % in the future if we cared.
			if (formatStr.Contains('%'))
				return null;

			// we found a format specifier, bail out.
			// sprintf(str, fmt) -> llvm.memcpy(align 1 str, align 1 fmt, strlen(fmt)+1)
			b.CreateMemCpy(dest, 1, ci.GetOperand(1), 1, GetAsSizeT(mLibrary, (uint64)(formatStr.Length + 1), ci.Module));
			// Copy the null byte.
			return ConstantInt.Get(ci.mType, (uint64)formatStr.Length);
		}

		// The remaining optimizations require the format string to be "%s" or "%c"
		// and have an extra operand.
		if ((formatStr.Length != 2) || (formatStr[0] != '%') || (ci.mNumArgs < 3))
			return null;

		// Decode the second character of the format string.
		if (formatStr[1] == 'c')
		{
			// sprintf(dst, "%c", chr) --> *(i8*)dst = chr; *((i8*)dst+1) = 0
			if (!ci.GetOperand(2).mType.IsInteger)
				return null;
			let v = b.CreateTrunc(ci.GetOperand(2), b.mContext.Int8Type, "char");
			var ptr = dest;
			b.CreateStore(v, ptr);
			ptr = b.CreateInBoundsGEP(b.mContext.Int8Type, ptr, scope Value[](b.GetInt32(1)), "nul");
			b.CreateStore(b.GetInt8(0), ptr);

			return ConstantInt.Get(ci.mType, 1);
		}

		if (formatStr[1] == 's')
		{
			// sprintf(dest, "%s", str) -> llvm.memcpy(align 1 dest, align 1 str,
			// strlen(str)+1)
			if (!ci.GetOperand(2).mType.IsPointer)
				return null;

			if (!ci.HasUses)
			{
				// sprintf(dest, "%s", str) -> strcpy(dest, str)
				return CopyFlags(ci, EmitStrCpy(dest, ci.GetOperand(2), b, mLibrary));
			}

			uint64 srcLen = ValueTracking.GetStringLength(ci.GetOperand(2));
			if (srcLen != 0)
			{
				b.CreateMemCpy(dest, 1, ci.GetOperand(2), 1, GetAsSizeT(mLibrary, srcLen, ci.Module));
				// Returns total number of characters written without null-character.
				return ConstantInt.Get(ci.mType, srcLen - 1);
			}
			else if (let v = EmitStpCpy(dest, ci.GetOperand(2), b, mLibrary))
			{
				// sprintf(dest, "%s", str) -> stpcpy(dest, str) - dest
				let ptrDiff = b.CreatePtrDiff(b.mContext.Int8Type, v, dest);
				return b.CreateIntCast(ptrDiff, ci.mType, false);
			}

			if (ci.Func.HasOptSize)
				return null;

			let len = EmitStrLen(ci.GetOperand(2), b, mLayout, mLibrary);
			if (len == null)
				return null;
			let incLen = b.CreateAdd(len, ConstantInt.Get(len.mType, 1), "leninc");
			b.CreateMemCpy(dest, 1, ci.GetOperand(2), 1, incLen);

			// The sprintf result is the unincremented number of bytes in the string.
			return b.CreateIntCast(len, ci.mType, false);
		}
		return null;
	}

	Value OptimizeSPrintF(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		let ft = callee.mValueType;
		if (let v = OptimizeSPrintFString(ci, b))
			return v;

		AnnotateNonNullNoUndefBasedOnAccess(ci, 0, 1);

		// sprintf(str, format, ...) -> siprintf(str, format, ...) if no floating
		// point arguments.
		if (IsLibFuncEmittable(m, mLibrary, .Siprintf) && !CallHasFloatingPointArgument(ci))
		{
			let siPrintFFn = GetOrInsertLibFunc(m, mLibrary, .Siprintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(siPrintFFn);
			b.Insert(new_);
			return new_;
		}

		// sprintf(str, format, ...) -> __small_sprintf(str, format, ...) if no 128-bit
		// floating point arguments.
		if (IsLibFuncEmittable(m, mLibrary, .SmallSprintf) && !CallHasFP128Argument(ci))
		{
			let smallSPrintFFn = GetOrInsertLibFunc(m, mLibrary, .SmallSprintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(smallSPrintFFn);
			b.Insert(new_);
			return new_;
		}

		return null;
	}

	// Transform an snprintf call CI with the bound N to format the string Str
	// either to a call to memcpy, or to single character a store, or to nothing,
	// and fold the result to a constant.  A nonnull StrArg refers to the string
	// argument being formatted.  Otherwise the call is one with N < 2 and
	// the "%c" directive to format a single character.
	Value EmitSnPrintfMemCpy(CallBase ci, Value strArg, StringView str, uint64 n, FoldingBuilder b)
	{
		int intBits = mLibrary.IntSize;
		uint64 intMax = Mask(intBits - 1);
		if ((uint64)str.Length > intMax)
		{
			// Bail if the string is longer than INT_MAX.  POSIX requires
			// implementations to set errno to EOVERFLOW in this case, in
			// addition to when N is larger than that (checked by the caller).
			return null;
		}

		let strLen = ConstantInt.Get(ci.mType, (uint64)str.Length);
		if (n == 0)
			return strLen;

		// Set to the number of bytes to copy fron StrArg which is also
		// the offset of the terinating nul.
		uint64 nCopy = 0;
		if (n > (uint64)str.Length)
		{
			// Copy the full string, including the terminating nul (which must
			// be present regardless of the bound).
			nCopy = (uint64)(str.Length + 1);
		}
		else
			nCopy = n - 1;

		let dstArg = ci.GetOperand(0);
		if ((nCopy != 0) && (strArg != null))
		{
			// Transform the call to lvm.memcpy(dst, fmt, N).
			CopyFlags(ci, b.CreateMemCpy(dstArg, 1, strArg, 1, GetAsSizeT(mLibrary, nCopy, ci.Module)));
		}

		if (n > (uint64)str.Length)
		{
			// Return early when the whole format string, including the final nul,
			// has been copied.
			return strLen;
		}

		// Otherwise, when truncating the string append a terminating nul.
		let int8Ty = b.mContext.Int8Type;
		let nulOff = b.mContext.GetInt(b.mContext.GetInt(intBits), nCopy);
		let dstEnd = b.CreateInBoundsGEP(int8Ty, dstArg, scope Value[](nulOff), "endptr");
		b.CreateStore(ConstantInt.Get(int8Ty, 0), dstEnd);
		return strLen;
	}

	Value OptimizeSnPrintFString(CallBase ci, FoldingBuilder b)
	{
		// Check for size
		let size = ci.GetOperand(1) as ConstantInt;
		if (size == null)
			return null;

		uint64 n = size.ZExtValue;
		uint64 intMax = Mask(mLibrary.IntSize - 1);
		if (n > intMax)
		{
			// Bail if the bound exceeds INT_MAX.  POSIX requires implementations
			// to set errno to EOVERFLOW in this case.
			return null;
		}

		let dstArg = ci.GetOperand(0);
		let fmtArg = ci.GetOperand(2);

		// Check for a fixed format string.
		StringView formatStr = .();
		if (!ValueTracking.GetConstantStringInfo(fmtArg, ref formatStr))
			return null;

		// If we just have a format string (nothing else crazy) transform it.
		if (ci.mNumArgs == 3)
		{
			if (formatStr.Contains('%'))
			{
				// Bail if the format string contains a directive and there are
				// no arguments.  We could handle "%%" in the future.
				return null;
			}

			return EmitSnPrintfMemCpy(ci, fmtArg, formatStr, n, b);
		}

		// The remaining optimizations require the format string to be "%s" or "%c"
		// and have an extra operand.
		if ((formatStr.Length != 2) || (formatStr[0] != '%') || (ci.mNumArgs != 4))
			return null;

		// Decode the second character of the format string.
		if (formatStr[1] == 'c')
		{
			if (n <= 1)
			{
				// Use an arbitary string of length 1 to transform the call into
				// either a nul store (N == 1) or a no-op (N == 0) and fold it
				// to one.
				let charStr = "*";
				return EmitSnPrintfMemCpy(ci, null, charStr, n, b);
			}

			// snprintf(dst, size, "%c", chr) --> *(i8*)dst = chr; *((i8*)dst+1) = 0
			if (!ci.GetOperand(3).mType.IsInteger)
				return null;
			let v = b.CreateTrunc(ci.GetOperand(3), b.mContext.Int8Type, "char");
			var ptr = dstArg;
			b.CreateStore(v, ptr);
			ptr = b.CreateInBoundsGEP(b.mContext.Int8Type, ptr, scope Value[](b.GetInt32(1)), "nul");
			b.CreateStore(b.GetInt8(0), ptr);
			return ConstantInt.Get(ci.mType, 1);
		}

		if (formatStr[1] != 's')
			return null;

		let strArg = ci.GetOperand(3);
		// snprintf(dest, size, "%s", str) to llvm.memcpy(dest, str, len+1, 1)
		StringView str = .();
		if (!ValueTracking.GetConstantStringInfo(strArg, ref str))
			return null;

		return EmitSnPrintfMemCpy(ci, strArg, str, n, b);
	}

	Value OptimizeSnPrintF(CallBase ci, FoldingBuilder b)
	{
		if (let v = OptimizeSnPrintFString(ci, b))
			return v;

		if (ValueTracking.IsKnownNonZero(ci.GetOperand(1), SimplifyQuery(mLayout)))
			AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		return null;
	}

	Value OptimizeFPrintFString(CallBase ci, FoldingBuilder b)
	{
		OptimizeErrorReporting(ci, b, 0);

		// All the optimizations depend on the format string.
		StringView formatStr = .();
		if (!ValueTracking.GetConstantStringInfo(ci.GetOperand(1), ref formatStr))
			return null;

		// Do not do any of the following transformations if the fprintf return
		// value is used, in general the fprintf return value is not compatible
		// with fwrite(), fputc() or fputs().
		if (ci.HasUses)
			return null;

		// fprintf(F, "foo") --> fwrite("foo", 3, 1, F)
		if (ci.mNumArgs == 2)
		{
			// Could handle %% -> % if we cared.
			if (formatStr.Contains('%'))
				return null;

			// We found a format specifier.
			return CopyFlags(ci, EmitFWrite(ci.GetOperand(1), GetAsSizeT(mLibrary, (uint64)formatStr.Length, ci.Module), ci.GetOperand(0), b, mLayout,
				mLibrary));
		}

		// The remaining optimizations require the format string to be "%s" or "%c"
		// and have an extra operand.
		if ((formatStr.Length != 2) || (formatStr[0] != '%') || (ci.mNumArgs < 3))
			return null;

		// Decode the second character of the format string.
		if (formatStr[1] == 'c')
		{
			// fprintf(F, "%c", chr) --> fputc((int)chr, F)
			if (!ci.GetOperand(2).mType.IsInteger)
				return null;
			let intTy = b.mContext.GetInt(mLibrary.IntSize);
			let v = b.CreateIntCast(ci.GetOperand(2), intTy, true, "chari");
			return CopyFlags(ci, EmitFPutC(v, ci.GetOperand(0), b, mLibrary));
		}

		if (formatStr[1] == 's')
		{
			// fprintf(F, "%s", str) --> fputs(str, F)
			if (!ci.GetOperand(2).mType.IsPointer)
				return null;
			return CopyFlags(ci, EmitFPutS(ci.GetOperand(2), ci.GetOperand(0), b, mLibrary));
		}
		return null;
	}

	Value OptimizeFPrintF(CallBase ci, FoldingBuilder b)
	{
		let m = ci.Module;
		let callee = ci.CalledFunction;
		let ft = callee.mValueType;
		if (let v = OptimizeFPrintFString(ci, b))
			return v;

		// fprintf(stream, format, ...) -> fiprintf(stream, format, ...) if no
		// floating point arguments.
		if (IsLibFuncEmittable(m, mLibrary, .Fiprintf) && !CallHasFloatingPointArgument(ci))
		{
			let fiPrintFFn = GetOrInsertLibFunc(m, mLibrary, .Fiprintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(fiPrintFFn);
			b.Insert(new_);
			return new_;
		}

		// fprintf(stream, format, ...) -> __small_fprintf(stream, format, ...) if no
		// 128-bit floating point arguments.
		if (IsLibFuncEmittable(m, mLibrary, .SmallFprintf) && !CallHasFP128Argument(ci))
		{
			let smallFPrintFFn = GetOrInsertLibFunc(m, mLibrary, .SmallFprintf, ft, callee.mAttributes);
			let new_ = (CallBase)ci.Clone();
			new_.SetCallee(smallFPrintFFn);
			b.Insert(new_);
			return new_;
		}

		return null;
	}

	Value OptimizeFWrite(CallBase ci, FoldingBuilder b)
	{
		OptimizeErrorReporting(ci, b, 3);

		// Get the element size and count.
		let sizeC = ci.GetOperand(1) as ConstantInt;
		let countC = ci.GetOperand(2) as ConstantInt;
		if ((sizeC != null) && (countC != null))
		{
			uint64 bytes = sizeC.ZExtValue * countC.ZExtValue;

			// If this is writing zero records, remove the call (it's a noop).
			if (bytes == 0)
				return ConstantInt.Get(ci.mType, 0);

			// If this is writing one byte, turn it into fputc.
			// This optimisation is only valid, if the return value is unused.
			if ((bytes == 1) && !ci.HasUses)
			{
				// fwrite(S,1,1,F) -> fputc(S[0],F)
				let char = b.CreateLoad(b.mContext.Int8Type, ci.GetOperand(0), "char");
				let intTy = b.mContext.GetInt(mLibrary.IntSize);
				let cast = b.CreateIntCast(char, intTy, true, "chari");
				let newCI = EmitFPutC(cast, ci.GetOperand(3), b, mLibrary);
				return (newCI != null) ? ConstantInt.Get(ci.mType, 1) : null;
			}
		}

		return null;
	}

	Value OptimizeFPuts(CallBase ci, FoldingBuilder b)
	{
		OptimizeErrorReporting(ci, b, 1);

		// Don't rewrite fputs to fwrite when optimising for size because fwrite
		// requires more arguments and thus extra MOVs are required.
		if (ci.Func.HasOptSize)
			return null;

		// We can't optimize if return value is used.
		if (ci.HasUses)
			return null;

		// fputs(s,F) --> fwrite(s,strlen(s),1,F)
		uint64 len = ValueTracking.GetStringLength(ci.GetOperand(0));
		if (len == 0)
			return null;

		// Known to have no uses (see above).
		int sizeTBits = mLibrary.GetSizeTSize(ci.Module);
		let sizeTTy = ci.Context.GetInt(sizeTBits);
		return CopyFlags(ci, EmitFWrite(ci.GetOperand(0), ConstantInt.Get(sizeTTy, len - 1), ci.GetOperand(1), b, mLayout, mLibrary));
	}

	Value OptimizePuts(CallBase ci, FoldingBuilder b)
	{
		AnnotateNonNullNoUndefBasedOnAccess(ci, 0);
		if (ci.HasUses)
			return null;

		// Check for a constant string.
		// puts("") -> putchar('\n')
		StringView str = .();
		if (ValueTracking.GetConstantStringInfo(ci.GetOperand(0), ref str) && str.IsEmpty)
		{
			// putchar takes an argument of the same type as puts returns, i.e.,
			// int, which need not be 32 bits wide.
			let intTy = ci.mType;
			return CopyFlags(ci, EmitPutChar(ConstantInt.Get(intTy, (uint64)'\n'), b, mLibrary));
		}

		return null;
	}

	/// Exit functions
	Value OptimizeExit(CallBase ci)
	{
		// Mark 'exit' as cold if its not exit(0) (success).
		APInt c = default;
		if (!ci.HasFnAttr(.Cold) && Match(ci.GetOperand(0), m_APInt(ref c)) && !c.IsZero)
			ci.AddFnAttr(.Cold);
		return null;
	}

	Value OptimizeBCopy(CallBase ci, FoldingBuilder b)
	{
		// bcopy(src, dst, n) -> llvm.memmove(dst, src, n)
		return CopyFlags(ci, b.CreateMemMove(ci.GetOperand(1), 1, ci.GetOperand(0), 1, ci.GetOperand(2)));
	}

	/// hasFloatVersion - Checks if there is a float version of the specified
	/// function by checking for an existing function with name FuncName + f
	bool HasFloatVersion(Module m, StringView funcName)
	{
		let floatFuncName = scope String(funcName);
		floatFuncName.Append('f');
		return IsLibFuncEmittable(m, mLibrary, floatFuncName);
	}

	Value OptimizeStringMemoryLibCall(CallBase ci, FoldingBuilder builder)
	{
		let m = ci.Module;
		LibFunc func = default;
		let callee = ci.CalledFunction;

		// Check for string/memory library functions.
		if (mLibrary.GetLibFunc(callee, out func) && IsLibFuncEmittable(m, mLibrary, func))
		{
			// Make sure we never change the calling convention.
			switch (func)
			{
			case .Strcat:
				return OptimizeStrCat(ci, builder);
			case .Strncat:
				return OptimizeStrNCat(ci, builder);
			case .Strchr:
				return OptimizeStrChr(ci, builder);
			case .Strrchr:
				return OptimizeStrRChr(ci, builder);
			case .Strcmp:
				return OptimizeStrCmp(ci, builder);
			case .Strncmp:
				return OptimizeStrNCmp(ci, builder);
			case .Strcpy:
				return OptimizeStrCpy(ci, builder);
			case .Stpcpy:
				return OptimizeStpCpy(ci, builder);
			case .Strlcpy:
				return OptimizeStrLCpy(ci, builder);
			case .Stpncpy:
				return OptimizeStringNCpy(ci, true, builder);
			case .Strncpy:
				return OptimizeStringNCpy(ci, false, builder);
			case .Strlen:
				return OptimizeStrLen(ci, builder);
			case .Strnlen:
				return OptimizeStrNLen(ci, builder);
			case .Strpbrk:
				return OptimizeStrPBrk(ci, builder);
			case .Strndup:
				return OptimizeStrNDup(ci, builder);
			case .Strtol, .Strtod, .Strtof, .Strtoul, .Strtoll, .Strtold, .Strtoull:
				return OptimizeStrTo(ci, builder);
			case .Strspn:
				return OptimizeStrSpn(ci, builder);
			case .Strcspn:
				return OptimizeStrCSpn(ci, builder);
			case .Strstr:
				return OptimizeStrStr(ci, builder);
			case .Memchr:
				return OptimizeMemChr(ci, builder);
			case .Memrchr:
				return OptimizeMemRChr(ci, builder);
			case .Bcmp:
				return OptimizeBCmp(ci, builder);
			case .Memcmp:
				return OptimizeMemCmp(ci, builder);
			case .Memcpy:
				return OptimizeMemCpy(ci, builder);
			case .Memccpy:
				return OptimizeMemCCpy(ci, builder);
			case .Mempcpy:
				return OptimizeMemPCpy(ci, builder);
			case .Memmove:
				return OptimizeMemMove(ci, builder);
			case .Memset:
				return OptimizeMemSet(ci, builder);
			case .Realloc:
				return OptimizeRealloc(ci, builder);
			case .Wcslen:
				return OptimizeWcslen(ci, builder);
			case .Bcopy:
				return OptimizeBCopy(ci, builder);
			default:
				break;
			}
		}
		return null;
	}

	Value OptimizeFloatingPointLibCall(CallBase ci, LibFunc func, FoldingBuilder builder)
	{
		let m = ci.Module;

		// Don't optimize calls that require strict floating point semantics.
		if (ci.IsStrictFP)
			return null;

		if (let v = OptimizeSymmetric(ci, func, builder))
			return v;

		switch (func)
		{
		case .Sinpif, .Sinpi:
			return OptimizeSinCosPi(ci, true, builder);
		case .Cospif, .Cospi:
			return OptimizeSinCosPi(ci, false, builder);
		case .Powf, .Pow, .Powl:
			return OptimizePow(ci, builder);
		case .Exp2l, .Exp2, .Exp2f:
			return OptimizeExp2(ci, builder);
		case .Fabsf, .Fabs, .Fabsl:
			return ReplaceUnaryCall(ci, builder, .Fabs);
		case .Sqrtf, .Sqrt, .Sqrtl:
			return OptimizeSqrt(ci, builder);
		case .Fmod, .Fmodf, .Fmodl:
			return OptimizeFMod(ci, builder);
		case .Logf, .Log, .Logl, .Log10f, .Log10, .Log10l, .Log1pf, .Log1p, .Log1pl, .Log2f, .Log2, .Log2l, .Logbf, .Logb, .Logbl:
			return OptimizeLog(ci, builder);
		case .Tan, .Tanf, .Tanl, .Sinh, .Sinhf, .Sinhl, .Asinh, .Asinhf, .Asinhl, .Cosh, .Coshf, .Coshl, .Atanh, .Atanhf, .Atanhl:
			return OptimizeTrigInversionPairs(ci, builder);
		case .Ceil:
			return ReplaceUnaryCall(ci, builder, .Ceil);
		case .Floor:
			return ReplaceUnaryCall(ci, builder, .Floor);
		case .Round:
			return ReplaceUnaryCall(ci, builder, .Round);
		case .Roundeven:
			return ReplaceUnaryCall(ci, builder, .Roundeven);
		case .Nearbyint:
			return ReplaceUnaryCall(ci, builder, .Nearbyint);
		case .Rint:
			return ReplaceUnaryCall(ci, builder, .Rint);
		case .Trunc:
			return ReplaceUnaryCall(ci, builder, .Trunc);
		case .Acos, .Acosh, .Asin, .Atan, .Cbrt, .Exp, .Exp10, .Expm1, .Cos, .Sin, .Tanh:
			if (mUnsafeFPShrink && HasFloatVersion(m, ci.CalledFunction.Name))
				return OptimizeUnaryDoubleFP(ci, builder, mLibrary, true);
			return null;
		case .Copysign:
			if (HasFloatVersion(m, ci.CalledFunction.Name))
				return OptimizeBinaryDoubleFP(ci, builder, mLibrary);
			return null;
		case .Fdim, .Fdimf, .Fdiml:
			return OptimizeFdim(ci, builder);
		case .Fminf, .Fmin, .Fminl, .Fmaxf, .Fmax, .Fmaxl:
			return OptimizeFMinFMax(ci, builder);
		case .FminimumNumf, .FminimumNum, .FminimumNuml, .FmaximumNumf, .FmaximumNum, .FmaximumNuml:
			return OptimizeFMinimumnumFMaximumnum(ci, builder);
		case .Cabs, .Cabsf, .Cabsl:
			return OptimizeCAbs(ci, builder);
		case .Remquo, .Remquof, .Remquol:
			return OptimizeRemquo(ci, builder);
		case .Nan, .Nanf, .Nanl:
			return OptimizeNaN(ci);
		default:
			return null;
		}
	}

	/// optimizeCall - Take the given call instruction and return a more
	/// optimal value to replace the instruction with or 0 if a more
	/// optimal form can't be found.  Note that the returned value may
	/// be equal to the instruction being optimized.  In this case all
	/// other instructions that use the given instruction were modified
	/// and the given instruction is dead.
	/// The call must not be an indirect call.
	public Value OptimizeCall(CallBase ci, FoldingBuilder builder)
	{
		let m = ci.Module;

		// TODO: Split out the code below that operates on FP calls so that
		//       we can all non-FP calls with the StrictFP attribute to be
		//       optimized.
		if (ci.IsNoBuiltin)
		{
			return null;
		}

		LibFunc func = default;
		let callee = ci.CalledFunction;
		bool isCallingConvC = TargetLibraryInfo.IsCallingConvCCompatible(ci);

		let guard = scope OperandBundlesGuard(builder);
		builder.mBundleSource = ci;

		// Narrowing the arguments of math functions is unsafe without fast math.
		if (InstCast.IsFPMathOperator(ci) && ci.IsFast)
			mUnsafeFPShrink = true;

		// First, check for intrinsics.
		if (let ii = AsIntrinsicInst(ci))
		{
			if (!isCallingConvC)
				return null;
			// The FP intrinsics have corresponding constrained versions so we don't
			// need to check for the StrictFP attribute here.
			switch (ii.IntrinsicID)
			{
			case .Pow:
				return OptimizePow(ci, builder);
			case .Exp2:
				return OptimizeExp2(ci, builder);
			case .Log, .Log2, .Log10:
				return OptimizeLog(ci, builder);
			case .Sqrt:
				return OptimizeSqrt(ci, builder);
			case .Memset:
				return OptimizeMemSet(ci, builder);
			case .Memcpy:
				return OptimizeMemCpy(ci, builder);
			case .Memmove:
				return OptimizeMemMove(ci, builder);
			case .Sin, .Cos:
				if (mUnsafeFPShrink)
					return OptimizeUnaryDoubleFP(ci, builder, mLibrary, true);
				return null;
			default:
				return null;
			}
		}

		// Also try to simplify calls to fortified library functions.
		if (let simplifiedFortifiedCI = mFortifiedSimplifier.OptimizeCall(ci, builder))
			return simplifiedFortifiedCI;

		// Then check for known library functions.
		if (mLibrary.GetLibFunc(callee, out func) && IsLibFuncEmittable(m, mLibrary, func))
		{
			// We never change the calling convention.
			if (!IgnoreCallingConv(func) && !isCallingConvC)
				return null;
			if (let v = OptimizeStringMemoryLibCall(ci, builder))
				return v;
			if (let v = OptimizeFloatingPointLibCall(ci, func, builder))
				return v;
			switch (func)
			{
			case .Ffs, .Ffsl, .Ffsll:
				return OptimizeFFS(ci, builder);
			case .Fls, .Flsl, .Flsll:
				return OptimizeFls(ci, builder);
			case .Abs, .Labs, .Llabs:
				return OptimizeAbs(ci, builder);
			case .Isdigit:
				return OptimizeIsDigit(ci, builder);
			case .Isascii:
				return OptimizeIsAscii(ci, builder);
			case .Toascii:
				return OptimizeToAscii(ci, builder);
			case .Atoi, .Atol, .Atoll:
				return OptimizeAtoi(ci, builder);
			case .Strtol, .Strtoll:
				return OptimizeStrToInt(ci, builder, true);
			case .Strtoul, .Strtoull:
				return OptimizeStrToInt(ci, builder, false);
			case .Printf:
				return OptimizePrintF(ci, builder);
			case .Sprintf:
				return OptimizeSPrintF(ci, builder);
			case .Snprintf:
				return OptimizeSnPrintF(ci, builder);
			case .Fprintf:
				return OptimizeFPrintF(ci, builder);
			case .Fwrite:
				return OptimizeFWrite(ci, builder);
			case .Fputs:
				return OptimizeFPuts(ci, builder);
			case .Puts:
				return OptimizePuts(ci, builder);
			case .Perror:
				return OptimizeErrorReporting(ci, builder);
			case .Vfprintf, .Fiprintf:
				return OptimizeErrorReporting(ci, builder, 0);
			case .Exit, .UnderExit:
				return OptimizeExit(ci);
			default:
				return null;
			}
		}
		return null;
	}

	public this(DataLayout dl, TargetLibraryInfo tli, DominatorTree dt, DomConditionCache dc, AssumptionCache ac,
		delegate void(Instruction inst, Value with) replacer, delegate void(Instruction inst) eraser)
	{
		mFortifiedSimplifier = new .(tli);
		mLayout = dl;
		mLibrary = tli;
		mTree = dt;
		mDomConditions = dc;
		mAssumptions = ac;
		mReplacer = replacer;
		mEraser = eraser;
	}

	/// Replace an instruction's uses with a value using our replacer.
	void ReplaceAllUsesWith(Instruction inst, Value with)
	{
		// Indirect through the replacer used in this instance.
		mReplacer(inst, with);
	}

	void SubstituteInParent(Instruction inst, Value with)
	{
		ReplaceAllUsesWith(inst, with);
		EraseFromParent(inst);
	}

	/// Erase an instruction from its parent with our eraser.
	void EraseFromParent(Instruction inst)
	{
		mEraser(inst);
	}

	// TODO:
	//   Additional cases that we need to add to this file:
	//
	// cbrt:
	//   * cbrt(expN(X))  -> expN(x/3)
	//   * cbrt(sqrt(x))  -> pow(x,1/6)
	//   * cbrt(cbrt(x))  -> pow(x,1/9)
	//
	// exp, expf, expl:
	//   * exp(log(x))  -> x
	//
	// log, logf, logl:
	//   * log(exp(x))   -> x
	//   * log(exp(y))   -> y*log(e)
	//   * log(exp10(y)) -> y*log(10)
	//   * log(sqrt(x))  -> 0.5*log(x)
	//
	// pow, powf, powl:
	//   * pow(sqrt(x),y) -> pow(x,y*0.5)
	//   * pow(pow(x,y),z)-> pow(x,y*z)
	//
	// signbit:
	//   * signbit(cnst) -> cnst'
	//   * signbit(nncst) -> 0 (if pstv is a non-negative constant)
	//
	// sqrt, sqrtf, sqrtl:
	//   * sqrt(expN(x))  -> expN(x*0.5)
	//   * sqrt(Nroot(x)) -> pow(x,1/(2*N))
	//   * sqrt(pow(x,y)) -> pow(|x|,y*0.5)
	//
}

/// Turns calls with checks of the buffer size into plain ones when the check cannot fail.
class FortifiedLibCallSimplifier : LibCallHelpers
{
	TargetLibraryInfo mLibrary;
	bool mOnlyLowerUnknownSize;

	// Fortified Library Call Optimizations
	bool IsFortifiedCallFoldable(CallBase ci, int objSizeOp, int? sizeOp = null, int? strOp = null, int? flagOp = null)
	{
		// If this function takes a flag argument, the implementation may use it to
		// perform extra checks. Don't fold into the non-checking variant.
		if (flagOp.HasValue)
		{
			let flag = ci.GetOperand(flagOp.Value) as ConstantInt;
			if ((flag == null) || !flag.mValue.IsZero)
				return false;
		}

		if (sizeOp.HasValue && (ci.GetOperand(objSizeOp) == ci.GetOperand(sizeOp.Value)))
			return true;

		if (let objSizeCI = ci.GetOperand(objSizeOp) as ConstantInt)
		{
			if (objSizeCI.mValue.IsAllOnes)
				return true;
			// If the object size wasn't -1 (unknown), bail out if we were asked to.
			if (mOnlyLowerUnknownSize)
				return false;
			if (strOp.HasValue)
			{
				uint64 len = ValueTracking.GetStringLength(ci.GetOperand(strOp.Value));
				// If the length is 0 we don't know how long it is and so we can't
				// remove the check.
				if (len != 0)
					AnnotateDereferenceableBytes(ci, strOp.Value, len);
				else
					return false;
				return objSizeCI.ZExtValue >= len;
			}

			if (sizeOp.HasValue)
			{
				if (let sizeCI = ci.GetOperand(sizeOp.Value) as ConstantInt)
					return objSizeCI.ZExtValue >= sizeCI.ZExtValue;
			}
		}
		return false;
	}

	Value OptimizeMemCpyChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3, 2))
		{
			let newCI = b.CreateMemCpy(ci.GetOperand(0), 1, ci.GetOperand(1), 1, ci.GetOperand(2));
			MergeAttributesAndFlags(newCI, ci);
			return ci.GetOperand(0);
		}
		return null;
	}

	Value OptimizeMemMoveChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3, 2))
		{
			let newCI = b.CreateMemMove(ci.GetOperand(0), 1, ci.GetOperand(1), 1, ci.GetOperand(2));
			MergeAttributesAndFlags(newCI, ci);
			return ci.GetOperand(0);
		}
		return null;
	}

	Value OptimizeMemSetChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3, 2))
		{
			let val = b.CreateIntCast(ci.GetOperand(1), b.mContext.Int8Type, false);
			let newCI = b.CreateMemSet(ci.GetOperand(0), val, ci.GetOperand(2), 1);
			MergeAttributesAndFlags(newCI, ci);
			return ci.GetOperand(0);
		}
		return null;
	}

	Value OptimizeMemPCpyChk(CallBase ci, FoldingBuilder b)
	{
		let dl = ci.Module.mDataLayout;
		if (IsFortifiedCallFoldable(ci, 3, 2))
		{
			if (let call = EmitMemPCpy(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, dl, mLibrary))
				return MergeAttributesAndFlags((CallBase)call, ci);
		}
		return null;
	}

	/// Str/Stp cpy are similar enough to be handled in the same functions.
	Value OptimizeStrpCpyChk(CallBase ci, FoldingBuilder b, LibFunc func)
	{
		let dl = ci.Module.mDataLayout;
		let dst = ci.GetOperand(0);
		let src = ci.GetOperand(1);
		let objSize = ci.GetOperand(2);

		// __stpcpy_chk(x,x,...)  -> x+strlen(x)
		if ((func == .StpcpyChk) && !mOnlyLowerUnknownSize && (dst == src))
		{
			let strLen = EmitStrLen(src, b, dl, mLibrary);
			return (strLen != null) ? b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](strLen)) : null;
		}

		// If a) we don't have any length information, or b) we know this will
		// fit then just lower to a plain st[rp]cpy. Otherwise we'll keep our
		// st[rp]cpy_chk call which may fail at runtime if the size is too long.
		// TODO: It might be nice to get a maximum length out of the possible
		// string lengths for varying.
		if (IsFortifiedCallFoldable(ci, 2, null, 1))
		{
			if (func == .StrcpyChk)
				return CopyFlags(ci, EmitStrCpy(dst, src, b, mLibrary));
			else
				return CopyFlags(ci, EmitStpCpy(dst, src, b, mLibrary));
		}

		if (mOnlyLowerUnknownSize)
			return null;

		// Maybe we can stil fold __st[rp]cpy_chk to __memcpy_chk.
		uint64 len = ValueTracking.GetStringLength(src);
		if (len != 0)
			AnnotateDereferenceableBytes(ci, 1, len);
		else
			return null;

		int sizeTBits = mLibrary.GetSizeTSize(ci.Module);
		let sizeTTy = ci.Context.GetInt(sizeTBits);
		let lenV = ConstantInt.Get(sizeTTy, len);
		let ret = EmitMemCpyChk(dst, src, lenV, objSize, b, dl, mLibrary);
		// If the function was an __stpcpy_chk, and we were able to fold it into
		// a __memcpy_chk, we still need to return the correct end pointer.
		if ((ret != null) && (func == .StpcpyChk))
			return b.CreateInBoundsGEP(b.mContext.Int8Type, dst, scope Value[](ConstantInt.Get(sizeTTy, len - 1)));
		return CopyFlags(ci, (CallBase)ret);
	}

	Value OptimizeStrLenChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 1, null, 0))
			return CopyFlags(ci, EmitStrLen(ci.GetOperand(0), b, ci.Module.mDataLayout, mLibrary));
		return null;
	}

	Value OptimizeStrpNCpyChk(CallBase ci, FoldingBuilder b, LibFunc func)
	{
		if (IsFortifiedCallFoldable(ci, 3, 2))
		{
			if (func == .StrncpyChk)
				return CopyFlags(ci, EmitStrNCpy(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, mLibrary));
			else
				return CopyFlags(ci, EmitStpNCpy(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, mLibrary));
		}

		return null;
	}

	Value OptimizeMemCCpyChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 4, 3))
			return CopyFlags(ci, EmitMemCCpy(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), ci.GetOperand(3), b, mLibrary));

		return null;
	}

	Value OptimizeSNPrintfChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3, 1, null, 2))
		{
			let variadicArgs = scope List<Value>();
			for (int i = 5; i < ci.mNumArgs; i++)
				variadicArgs.Add(ci.GetOperand(i));
			return CopyFlags(ci, EmitSNPrintf(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(4), variadicArgs, b, mLibrary));
		}

		return null;
	}

	Value OptimizeSPrintfChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 2, null, null, 1))
		{
			let variadicArgs = scope List<Value>();
			for (int i = 4; i < ci.mNumArgs; i++)
				variadicArgs.Add(ci.GetOperand(i));
			return CopyFlags(ci, EmitSPrintf(ci.GetOperand(0), ci.GetOperand(3), variadicArgs, b, mLibrary));
		}

		return null;
	}

	Value OptimizeStrCatChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 2))
			return CopyFlags(ci, EmitStrCat(ci.GetOperand(0), ci.GetOperand(1), b, mLibrary));

		return null;
	}

	Value OptimizeStrLCat(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3))
			return CopyFlags(ci, EmitStrLCat(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, mLibrary));

		return null;
	}

	Value OptimizeStrNCatChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3))
			return CopyFlags(ci, EmitStrNCat(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, mLibrary));

		return null;
	}

	Value OptimizeStrLCpyChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3))
			return CopyFlags(ci, EmitStrLCpy(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(2), b, mLibrary));

		return null;
	}

	Value OptimizeVSNPrintfChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 3, 1, null, 2))
			return CopyFlags(ci, EmitVSNPrintf(ci.GetOperand(0), ci.GetOperand(1), ci.GetOperand(4), ci.GetOperand(5), b, mLibrary));

		return null;
	}

	Value OptimizeVSPrintfChk(CallBase ci, FoldingBuilder b)
	{
		if (IsFortifiedCallFoldable(ci, 2, null, null, 1))
			return CopyFlags(ci, EmitVSPrintf(ci.GetOperand(0), ci.GetOperand(3), ci.GetOperand(4), b, mLibrary));

		return null;
	}

	/// Take the given call instruction and return a more
	/// optimal value to replace the instruction with or 0 if a more
	/// optimal form can't be found.
	/// The call must not be an indirect call.
	public Value OptimizeCall(CallBase ci, FoldingBuilder builder)
	{
		// FIXME: We shouldn't be changing "nobuiltin" or TLI unavailable calls here.
		// Some clang users checked for _chk libcall availability using:
		//   __has_builtin(__builtin___memcpy_chk)
		// When compiling with -fno-builtin, this is always true.
		// When passing -ffreestanding/-mkernel, which both imply -fno-builtin, we
		// end up with fortified libcalls, which isn't acceptable in a freestanding
		// environment which only provides their non-fortified counterparts.
		//
		// Until we change clang and/or teach external users to check for availability
		// differently, disregard the "nobuiltin" attribute and TLI::has.
		//
		// PR23093.
		LibFunc func = default;
		let callee = ci.CalledFunction;
		bool isCallingConvC = TargetLibraryInfo.IsCallingConvCCompatible(ci);

		let guard = scope OperandBundlesGuard(builder);
		builder.mBundleSource = ci;

		// First, check that this is a known library functions and that the prototype
		// is correct.
		if (!mLibrary.GetLibFunc(callee, out func))
			return null;

		// We never change the calling convention.
		if (!IgnoreCallingConv(func) && !isCallingConvC)
			return null;

		switch (func)
		{
		case .MemcpyChk:
			return OptimizeMemCpyChk(ci, builder);
		case .MempcpyChk:
			return OptimizeMemPCpyChk(ci, builder);
		case .MemmoveChk:
			return OptimizeMemMoveChk(ci, builder);
		case .MemsetChk:
			return OptimizeMemSetChk(ci, builder);
		case .StpcpyChk, .StrcpyChk:
			return OptimizeStrpCpyChk(ci, builder, func);
		case .StrlenChk:
			return OptimizeStrLenChk(ci, builder);
		case .StpncpyChk, .StrncpyChk:
			return OptimizeStrpNCpyChk(ci, builder, func);
		case .MemccpyChk:
			return OptimizeMemCCpyChk(ci, builder);
		case .SnprintfChk:
			return OptimizeSNPrintfChk(ci, builder);
		case .SprintfChk:
			return OptimizeSPrintfChk(ci, builder);
		case .StrcatChk:
			return OptimizeStrCatChk(ci, builder);
		case .StrlcatChk:
			return OptimizeStrLCat(ci, builder);
		case .StrncatChk:
			return OptimizeStrNCatChk(ci, builder);
		case .StrlcpyChk:
			return OptimizeStrLCpyChk(ci, builder);
		case .VsnprintfChk:
			return OptimizeVSNPrintfChk(ci, builder);
		case .VsprintfChk:
			return OptimizeVSPrintfChk(ci, builder);
		default:
			break;
		}
		return null;
	}

	public this(TargetLibraryInfo tli, bool onlyLowerUnknownSize = false)
	{
		mLibrary = tli;
		mOnlyLowerUnknownSize = onlyLowerUnknownSize;
	}
}
