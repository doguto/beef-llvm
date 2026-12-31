// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetLowering.h (what combining and legalizing nodes asks a target)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Support;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// Lets target to control the following reassociation of operands: (op (op x,
	/// c1), y) -> (op (op x, y), c1) where N0 is (op x, c1) and N1 is y. By
	/// default consider profitable any case where N0 has single use.
	public virtual bool IsReassocProfitable(SelectionDAG dag, SDValue n0, SDValue n1) => n0.HasOneUse;
	/// Whether to form op(vecreduce(x), vecreduce(y)) from vecreduce(op(x, y)) and back.
	public virtual bool ShouldReassociateReduction(int32 redOpc, EVT type) => true;
	/// Whether an index of a gather or scatter need not be extended.
	public virtual bool ShouldRemoveExtendFromGSIndex(SDValue extend, EVT dataVT) => false;
	/// Whether to use branches in place of selects whose condition is unlikely to be predicted right.
	public bool IsPredictableSelectExpensive => mPredictableSelectIsExpensive;
	/// Whether the FMAD that would come out of combining the node is legal.
	public virtual bool IsFMADLegal(SelectionDAG dag, SDNode n) => IsOperationLegal(ISD.FMAD, n.GetType(0));
	/// Return true when the decision to generate FMA's (or FMS, FMLA etc) rather
	/// than FMUL and ADD is delegated to the machine combiner.
	public virtual bool GenerateFMAsInMachineCombiner(EVT type, CodeGenOptLevel optLevel) => false;
	/// Whether accesses whose target flags differ may become one.
	public virtual bool AreTwoSDNodeTargetMMOFlagsMergeable(MemSDNode x, MemSDNode y) => true;
	/// Return true if the target supplies and combines to a paired load
	/// two loaded values of type LoadedType next to each other in memory.
	/// RequiredAlignment gives the minimal alignment constraints that must be met
	/// to be able to select this paired load.
	public virtual bool HasPairedLoad(EVT loadedType, ref uint64 requiredAlignment) => false;
	public virtual MachineMemOperand.Flags GetTargetMMOFlags(MemSDNode node) => .None;

	/// Return the preferred type to use for a shift opcode, given the shifted
	/// amount type is \p ShiftValueTy.
	/// Returns the type to be used for the EVL/AVL operand of VP nodes:
	/// ISD::VP_ADD, ISD::VP_SUB, etc. It must be a legal scalar integer type,
	/// and must be at least as large as i32. The EVL is implicitly zero-extended
	/// to any larger type.
	public virtual MVT GetVPExplicitVectorLengthTy() => MVT.i32;
	/// Return true if it is profitable to convert a select of FP constants into
	/// a constant pool load whose address depends on the select condition. The
	/// parameter may be used to differentiate a select with FP compare from
	/// integer compare.
	public virtual bool ReduceSelectOfFPConstantLoads(EVT cmpOpVT) => true;
	/// Return true if the target has BitExtract instructions.
	public bool HasExtractBitsInsn() => mHasExtractBitsInsn;
	/// There are two general methods for expanding a BUILD_VECTOR node:
	///  1. Use SCALAR_TO_VECTOR on the defined scalar values and then shuffle
	///     them together.
	///  2. Build the vector on the stack and then load it.
	/// If this function returns true, then method (1) will be used, subject to
	/// the constraint that all of the necessary shuffles are legal (as determined
	/// by isShuffleMaskLegal). If this function returns false, then method (2) is
	/// always used. The vector type, and the number of defined values, are
	/// provided.
	public virtual bool ShouldExpandBuildVectorWithShuffles(EVT unused1, int definedValues) => definedValues < 3;
	/// Return true if integer divide is usually cheaper than a sequence of
	/// several shifts, adds, and multiplies for this target.
	/// The definition of "cheaper" may depend on whether we're optimizing
	/// for speed or for size.
	public virtual bool IsIntDivCheap(EVT type, AttributeList attr) => false;
	/// Return true if the target can handle a standalone remainder operation.
	public virtual bool HasStandaloneRem(EVT type) => true;
	/// Return true if SQRT(X) shouldn't be replaced with X*RSQRT(X).
	public virtual bool IsFsqrtCheap(SDValue x, SelectionDAG dag) => false;
	/// Return true if it is expected to be cheaper to do a store of vector
	/// constant with the given size and type for the address space than to
	/// store the individual scalar element constants.
	public virtual bool StoreOfVectorConstantIsCheap(bool isZero, EVT memVT, int numElem, int addrSpace) => isZero;
	/// Allow store merging for the specified type after legalization in addition
	/// to before legalization. This may transform stores that do not exist
	/// earlier (for example, stores created from intrinsics).
	public virtual bool MergeStoresAfterLegalization(EVT memVT) => true;
	/// Returns if it's reasonable to merge stores to MemVT size.
	public virtual bool CanMergeStoresTo(int asValue, EVT memVT, MachineFunction mf) => true;
	/// Return true if it is cheap to speculate a call to intrinsic cttz.
	public virtual bool IsCheapToSpeculateCttz(IRType ty) => false;
	/// Return true if it is cheap to speculate a call to intrinsic ctlz.
	public virtual bool IsCheapToSpeculateCtlz(IRType ty) => false;
	/// Return true if ctlz instruction is fast.
	public virtual bool IsCtlzFast() => false;
	/// Return true if ctpop instruction is fast.
	public virtual bool IsCtpopFast(EVT type) => IsOperationLegal(ISD.CTPOP, type);
	/// Return the maximum number of "x & (x - 1)" operations that can be done
	/// instead of deferring to a custom CTPOP.
	public virtual int GetCustomCtpopCost(EVT type, CondCode cond) => 1;
	/// Return true if instruction generated for equality comparison is folded
	/// with instruction generated for signed comparison.
	public virtual bool IsEqualityCmpFoldedWithSignedCmp() => true;
	/// Return true if it is cheaper to split the store of a merged int val
	/// from a pair of smaller values into multiple stores.
	public virtual bool IsMultiStoresCheaperThanBitsMerge(EVT lTy, EVT hTy) => false;
	/// Return if the target supports combining a
	/// chain like:
	/// \code
	///   %andResult = and %val1, #mask
	///   %icmpResult = icmp %andResult, 0
	/// \endcode
	/// into a single machine instruction of a form like:
	/// \code
	///   cc = test %register, #mask
	/// \endcode
	public virtual bool IsMaskAndCmp0FoldingBeneficial(Instruction andI) => false;
	/// Use bitwise logic to make pairs of compares more efficient. For example:
	/// and (seteq A, B), (seteq C, D) --> seteq (or (xor A, B), (xor C, D)), 0
	/// This should be true when it takes more than one instruction to lower
	/// setcc (cmp+set on x86 scalar), when bitwise ops are faster than logic on
	/// condition bits (crand on PowerPC), and/or when reducing cmp+br is a win.
	public virtual bool ConvertSetCCLogicToBitwiseLogic(EVT type) => false;
	/// Return the preferred operand type if the target has a quick way to compare
	/// integer values of the given size. Assume that any legal integer type can
	/// be compared efficiently. Targets may override this to allow illegal wide
	/// types to return a vector type if there is support to compare that type.
	public virtual MVT HasFastEqualityCompare(int numBits)
	{
		let type = MVT.Integer(numBits);
		return ((type != .Invalid) && IsTypeLegal(type)) ? type : .Invalid;
	}

	/// Return true if the target should transform:
	/// (X & Y) == Y ---> (~X & Y) == 0
	/// (X & Y) != Y ---> (~X & Y) != 0
	/// This may be profitable if the target has a bitwise and-not operation that
	/// sets comparison flags. A target may want to limit the transformation based
	/// on the type of Y or if Y is a constant.
	/// Note that the transform will not occur if Y is known to be a power-of-2
	/// because a mask and compare of a single bit can be handled by inverting the
	/// predicate, for example:
	/// (X & 8) == 8 ---> (X & 8) != 0
	public virtual bool HasAndNotCompare(SDValue y) => false;
	/// Return true if the target has a bitwise and-not operation:
	/// X = ~A & B
	/// This can be used to simplify select or other instructions.
	public virtual bool HasAndNot(SDValue x) => HasAndNotCompare(x);
	/// Return true if the target has a bit-test instruction:
	///   (X & (1 << Y)) ==/!= 0
	/// This knowledge can be used to prevent breaking the pattern,
	/// or creating it if it could be recognized.
	public virtual bool HasBitTest(SDValue x, SDValue y) => false;
	/// There are two ways to clear extreme bits (either low or high):
	/// Mask:    x &  (-1 << y)  (the instcombine canonical form)
	/// Shifts:  x >> y << y
	/// Return true if the variant with 2 variable shifts is preferred.
	/// Return false if there is no preference.
	public virtual bool ShouldFoldMaskToVariableShiftPair(SDValue x) => false;
	/// Return true if it is profitable to fold a pair of shifts into a mask.
	/// This is usually true on most targets. But some targets, like Thumb1,
	/// have immediate shift instructions, but no immediate "and" instruction;
	/// this makes the fold unprofitable.
	public virtual bool ShouldFoldConstantShiftPairToMask(SDNode n) => true;
	/// Should we tranform the IR-optimal check for whether given truncation
	/// down into KeptBits would be truncating or not:
	///   (add %x, (1 << (KeptBits-1))) srccond (1 << KeptBits)
	/// Into it's more traditional form:
	///   ((%x << C) a>> C) dstcond %x
	/// Return true if we should transform.
	/// Return false if there is no preference.
	public virtual bool ShouldTransformSignedTruncationCheck(EVT xvt, int keptBits) => false;
	/// Given the pattern
	///   (X & (C l>>/<< Y)) ==/!= 0
	/// return true if it should be transformed into:
	///   ((X <</l>> Y) & C) ==/!= 0
	/// WARNING: if 'X' is a constant, the fold may deadlock!
	/// FIXME: we could avoid passing XC, but we can't use isConstOrConstSplat()
	///        here because it can end up being not linked in.
	public virtual bool ShouldProduceAndByConstByHoistingConstFromShiftsLHSOfAnd(SDValue x, ConstantSDNode xc, ConstantSDNode cc, SDValue y, int32 oldShiftOpcode,
		int32 newShiftOpcode, SelectionDAG dag)
	{
		if (HasBitTest(x, y))
		{
			// One interesting pattern that we'd want to form is 'bit test':
			//   ((1 << Y) & C) ==/!= 0
			// But we also need to be careful not to try to reverse that fold.
			// Is this '1 << Y' ?
			if ((oldShiftOpcode == ISD.SHL) && cc.IsOne)
				return false;
			// Keep the 'bit test' pattern.
			// Will it be '1 << Y' after the transform ?
			if ((xc != null) && (newShiftOpcode == ISD.SHL) && xc.IsOne)
				return true;
			// Do form the 'bit test' pattern.
		}
		// If 'X' is a constant, and we transform, then we will immediately
		// try to undo the fold, thus causing endless combine loop.
		// So by default, let's assume everyone prefers the fold
		// iff 'X' is not a constant.
		return xc == null;
	}

	/// Return true if its desirable to perform the following transform:
	/// (fmul C, (uitofp Pow2))
	///     -> (bitcast_to_FP (add (bitcast_to_INT C), Log2(Pow2) << mantissa))
	/// (fdiv C, (uitofp Pow2))
	///     -> (bitcast_to_FP (sub (bitcast_to_INT C), Log2(Pow2) << mantissa))
	/// This is only queried after we have verified the transform will be bitwise
	/// equals.
	/// SDNode *N      : The FDiv/FMul node we want to transform.
	/// SDValue FPConst: The Float constant operand in `N`.
	/// SDValue IntPow2: The Integer power of 2 operand in `N`.
	public virtual bool OptimizeFMulOrFDivAsShiftAddBitcast(SDNode n, SDValue fpConst, SDValue intPow2) => n.mOpcode == ISD.FDIV;
	/// Given:
	///    (icmp eq/ne (and X, C0), (shift X, C1))
	/// or
	///    (icmp eq/ne X, (rotate X, CPow2))
	/// If C0 is a mask or shifted mask and the shift amt (C1) isolates the
	/// remaining bits (i.e something like `(x64 & UINT32_MAX) == (x64 >> 32)`)
	/// Do we prefer the shift to be shift-right, shift-left, or rotate.
	/// Note: Its only valid to convert the rotate version to the shift version iff
	/// the shift-amt (`C1`) is a power of 2 (including 0).
	/// If ShiftOpc (current Opcode) is returned, do nothing.
	public virtual int32 PreferedOpcodeForCmpEqPiecesOfOperand(EVT type, int32 shiftOpc, bool mayTransformRotate, APInt shiftOrRotateAmt, APInt? andMask) => shiftOpc;
	/// These two forms are equivalent:
	///   sub %y, (xor %x, -1)
	///   add (add %x, 1), %y
	/// The variant with two add's is IR-canonical.
	/// Some targets may prefer one to the other.
	public virtual bool PreferIncOfAddToSubOfNot(EVT type) => true;
	/// By default prefer folding (abs (sub nsw x, y)) -> abds(x, y). Some targets
	/// may want to avoid this to prevent loss of sub_nsw pattern.
	public virtual bool PreferABDSToABSWithNSW(EVT type) => true;
	/// Return true if the target wants to transform Op(Splat(X)) -> Splat(Op(X))
	public virtual bool PreferScalarizeSplat(SDNode n) => true;
	/// Return true if the target wants to transform:
	/// (TruncVT truncate(sext_in_reg(VT X, ExtVT))
	///  -> (TruncVT sext_in_reg(truncate(VT X), ExtVT))
	/// Some targets might prefer pre-sextinreg to improve truncation/saturation.
	public virtual bool PreferSextInRegOfTruncate(EVT truncVT, EVT type, EVT extVT) => true;
	/// Return true if the target can combine store(extractelement VectorTy,
	/// Idx).
	/// \p Cost[out] gives the cost of that transformation when this is true.
	public virtual bool CanCombineStoreAndExtract(IRType vectorTy, Value idx, ref int cost) => false;
	/// Return true if inserting a scalar into a variable element of an undef
	/// vector is more efficiently handled by splatting the scalar instead.
	public virtual bool ShouldSplatInsEltVarIndex(EVT unused1) => false;
	/// Return true if target always benefits from combining into FMA for a
	/// given value type. This must typically return false on targets where FMA
	/// takes more cycles to execute than FADD.
	public virtual bool EnableAggressiveFMAFusion(EVT type) => false;
	/// Return true if target always benefits from combining into FMA for a
	/// given value type. This must typically return false on targets where FMA
	/// takes more cycles to execute than FADD.
	public virtual bool EnableAggressiveFMAFusion(LLT ty) => false;
	/// Promote the given target boolean to a target boolean of the given type.
	/// A target boolean is an integer value, not necessarily of type i1, the bits
	/// of which conform to getBooleanContents.
	/// ValVT is the type of values that produced the boolean.
	public SDValue PromoteTargetBoolean(SelectionDAG dag, SDValue boolValue, EVT valVT)
	{
		SDLoc loc = boolValue;
		let boolVT = GetSetCCResultType(dag.mDataLayout, valVT);
		let extendCode = GetExtendForContent(GetBooleanContents(valVT));
		return dag.GetNode(extendCode, loc, boolVT, boolValue);
	}

	public virtual ShiftLegalizationStrategy PreferredShiftLegalizationStrategy(SelectionDAG dag, SDNode n, int expansionFactor)
	{
		if (expansionFactor == 1)
			return .ExpandToParts;
		return .ExpandThroughStack;
	}

	/// Targets can use this to indicate that they only support *some*
	/// VECTOR_SHUFFLE operations, those with specific masks.  By default, if a
	/// target supports the VECTOR_SHUFFLE node, all mask values are assumed to be
	/// legal.
	public virtual bool IsShuffleMaskLegal(Span<int32> unused1, EVT unused2) => true;
	/// Similar to isShuffleMaskLegal. Targets can use this to indicate if there
	/// is a suitable VECTOR_SHUFFLE that can be used to replace a VAND with a
	/// constant pool entry.
	public virtual bool IsVectorClearMaskLegal(Span<int32> unused1, EVT unused2) => false;
	/// If true, then instruction selection should seek to shrink the FP constant
	/// of the specified type to a smaller type in order to save space and / or
	/// reduce runtime.
	public virtual bool ShouldShrinkFPConstant(EVT unused1) => true;
	/// Return true if it is profitable to reduce a load to a smaller type.
	/// \p ByteOffset is only set if we know the pointer offset at compile time
	/// otherwise we should assume that additional pointer math is required.
	/// Example: (i16 (trunc (i32 (load x))) -> i16 load x
	/// Example: (i16 (trunc (srl (i32 (load x)), 16)) -> i16 load x+2
	public virtual bool ShouldReduceLoadWidth(SDNode load, LoadExtType extTy, EVT newVT, int? byteOffset = null)
	{
		// By default, assume that it is cheaper to extract a subvector from a wide
		// vector load rather than creating multiple narrow vector loads.
		if (newVT.IsVector && !(SDValue(load, 0).HasOneUse))
			return false;
		return true;
	}

	/// Return true (the default) if it is profitable to remove a sext_inreg(x)
	/// where the sext is redundant, and use x directly.
	public virtual bool ShouldRemoveRedundantExtend(SDValue op) => true;
	/// Indicates if any padding is guaranteed to go at the most significant bits
	/// when storing the type to memory and the type size isn't equal to the store
	/// size.
	public bool IsPaddedAtMostSignificantBitsWhenStored(EVT type) => type.IsScalarInteger && !type.IsByteSized;
	/// When splitting a value of the specified type into parts, does the Lo
	/// or Hi part come first?  This usually follows the endianness, except
	/// for ppcf128, where the Hi part always comes first.
	public bool HasBigEndianPartOrdering(EVT type, DataLayout loc) => loc.mBigEndian || (type == MVT.ppcf128);
	public int GetGatherAllAliasesMaxDepth() => mGatherAllAliasesMaxDepth;
	/// Returns the size of the platform's va_list object.
	public virtual int GetVaListSizeInBits(DataLayout loc) => GetPointerTy(loc).Bits;
	/// \brief Get maximum # of store operations to be glued together
	/// This function returns the maximum number of store operations permitted
	/// to glue together during lowering of llvm.memcpy. The value is set by
	///  the target at the performance threshold for such a replacement.
	public virtual int GetMaxGluedStoresPerMemcpy() => mMaxGluedStoresPerMemcpy;
	/// If a physical register, this specifies the register that
	/// llvm.savestack/llvm.restorestack should save and restore.
	public Register GetStackPointerRegisterToSaveRestore() => mStackPointerRegister;
	/// Returns how the platform's atomic operations are extended (ZERO_EXTEND,
	/// SIGN_EXTEND, or ANY_EXTEND).
	/// Has the target lower a node with custom lowering. No value means that it leaves the node as it is, or has the default expansion done.
	public virtual SDValue LowerOperation(SDValue op, SelectionDAG dag) => CodeGenError.Fatal("the target has no custom lowering of this operation");

	/// Has the target lower a node with a type that is not legal. No results mean that it does not do so.
	public virtual void LowerOperationWrapper(SDNode node, List<SDValue> results, SelectionDAG dag)
	{
		let result = LowerOperation(SDValue(node, 0), dag);
		if (!result.IsValid)
			return;
		// If the original node has one result, take the return value from LowerOperation as is. It might not be result number 0.
		if (node.NumValues == 1)
		{
			results.Add(result);
			return;
		}
		// If the original node has multiple results, then the return node should have the same number of results.
		Runtime.Assert(node.NumValues == result.mNode.NumValues, "lowering returned the wrong number of results");
		for (int i < node.NumValues)
			results.Add(result.GetValue(i));
	}

	public virtual int32 GetExtendForAtomicOps() => ISD.ZERO_EXTEND;
	/// Returns how the platform's atomic compare and swap expects its comparison
	/// value to be extended (ZERO_EXTEND, SIGN_EXTEND, or ANY_EXTEND). This is
	/// separate from getExtendForAtomicOps, which is concerned with the
	/// sign-extension of the instruction's output, whereas here we are concerned
	/// with the sign-extension of the input. For targets with compare-and-swap
	/// instructions (or sub-word comparisons in their LL/SC loop expansions),
	/// the input can be ANY_EXTEND, but the output will still have a specific
	/// extension.
	public virtual int32 GetExtendForAtomicCmpSwapArg() => ISD.ANY_EXTEND;
	/// Returns how the platform's atomic rmw operations expect their input
	/// argument to be extended (ZERO_EXTEND, SIGN_EXTEND, or ANY_EXTEND).
	public virtual int32 GetExtendForAtomicRMWArg(int op) => ISD.ANY_EXTEND;
	/// @}
	/// Returns true if we should normalize
	/// select(N0&N1, X, Y) => select(N0, select(N1, X, Y), Y) and
	/// select(N0|N1, X, Y) => select(N0, select(N1, X, Y, Y)) if it is likely
	/// that it saves us from materializing N0 and N1 in an integer register.
	/// Targets that are able to perform and/or on flags should return false here.
	public virtual bool ShouldNormalizeToSelectSequence(Context context, EVT type)
	{
		// If a target has multiple condition registers, then it likely has logical
		// operations on those registers.
		if (HasMultipleConditionRegisters(type))
			return false;
		// Only do the transform if the value won't be split into multiple
		// registers.
		let action = GetTypeAction(type);
		return (action != LegalizeTypeAction.ExpandInteger) && (action != LegalizeTypeAction.ExpandFloat) && (action != LegalizeTypeAction.SplitVector);
	}

	public virtual bool IsProfitableToCombineMinNumMaxNum(EVT type) => true;
	/// Return true if a select of constants (select Cond, C1, C2) should be
	/// transformed into simple math ops with the condition value. For example:
	/// select Cond, C1, C1-1 --> add (zext Cond), C1-1
	public virtual bool ConvertSelectOfConstantsToMath(EVT type) => false;
	/// Return true if it is profitable to transform an integer
	/// multiplication-by-constant into simpler operations like shifts and adds.
	/// This may be true if the target does not directly support the
	/// multiplication operation for the specified type or the sequence of simpler
	/// ops is faster than the multiply.
	public virtual bool DecomposeMulByConstant(Context context, EVT type, SDValue c) => false;
	/// Return true if it may be profitable to transform
	/// (mul (add x, c1), c2) -> (add (mul x, c2), c1*c2).
	/// This may not be true if c1 and c2 can be represented as immediates but
	/// c1*c2 cannot, for example.
	/// The target should check if c1, c2 and c1*c2 can be represented as
	/// immediates, or have to be materialized into registers. If it is not sure
	/// about some cases, a default true can be returned to let the DAGCombiner
	/// decide.
	/// AddNode is (add x, c1), and ConstNode is c2.
	public virtual bool IsMulAddWithConstProfitable(SDValue addNode, SDValue constNode) => true;
	/// Return true if it is more correct/profitable to use strict FP_TO_INT
	/// conversion operations - canonicalizing the FP source value instead of
	/// converting all cases and then selecting based on value.
	/// This may be true if the target throws exceptions for out of bounds
	/// conversions or has fast FP CMOV.
	public virtual bool ShouldUseStrictFPTOINT(EVT fpVT, EVT intVT, bool isSigned) => false;
	/// Return true if it is beneficial to expand an @llvm.powi.* intrinsic.
	/// If not optimizing for size, expanding @llvm.powi.* intrinsics is always
	/// considered beneficial.
	/// If optimizing for size, expansion is only considered beneficial for upto
	/// 5 multiplies and a divide (if the exponent is negative).
	public bool IsBeneficialToExpandPowI(int64 exponent, bool optForSize)
	{
		var exponent;
		if (exponent < 0)
			exponent = -exponent;
		let e = (uint64)exponent;
		return !optForSize || ((MathExtras.PopCount(e) + MathExtras.Log2(e)) < 7);
	}

	/// Return true if the specified immediate is legal icmp immediate, that is
	/// the target has icmp instructions which can compare a register against the
	/// immediate without having to materialize the immediate into a register.
	public virtual bool IsLegalICmpImmediate(int64 unused1) => true;
	/// Return true if the specified immediate is legal add immediate, that is the
	/// target has add instructions which can add a register with the immediate
	/// without having to materialize the immediate into a register.
	public virtual bool IsLegalAddImmediate(int64 unused1) => true;
	/// Return true if adding the specified scalable immediate is legal, that is
	/// the target has add instructions which can add a register with the
	/// immediate (multiplied by vscale) without having to materialize the
	/// immediate into a register.
	public virtual bool IsLegalAddScalableImmediate(int64 unused1) => false;
	/// Return true if the node is a math/logic binary operator.
	public virtual bool IsBinOp(int32 opcode)
	{
		// A commutative binop must be a binop.
		if (IsCommutativeBinOp(opcode))
			return true;
		// These are non-commutative binops.
		switch (opcode)
		{
		case ISD.SUB, ISD.SHL, ISD.SRL, ISD.SRA, ISD.ROTL, ISD.ROTR, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM, ISD.SSUBSAT, ISD.USUBSAT, ISD.FSUB, ISD.FDIV,
			ISD.FREM:
			return true;
		default:
			return false;
		}
	}

	public virtual bool IsProfitableToHoist(Instruction i) => true;
	/// Return true if the extension represented by \p I is free.
	/// Unlikely the is[Z|FP]ExtFree family which is based on types,
	/// this method can use the context provided by \p I to decide
	/// whether or not \p I is free.
	/// This method extends the behavior of the is[Z|FP]ExtFree family.
	/// In other words, if is[Z|FP]Free returns true, then this method
	/// returns true as well. The converse is not true.
	/// The target can perform the adequate checks by overriding isExtFreeImpl.
	/// \pre \p I must be a sign, zero, or fp extension.
	public bool IsExtFree(Instruction i)
	{
		switch (i.mOpcode)
		{
		case .FPExt:
			if (IsFPExtFree(EVT.Of(i.mType), EVT.Of(i.GetOperand(0).mType)))
				return true;
		case .ZExt:
			if (IsZExtFree(i.GetOperand(0).mType, i.mType))
				return true;
		case .SExt:
			break;
		default:
			Runtime.FatalError("Instruction is not an extension");
		}
		return IsExtFreeImpl(i);
	}

	/// Return true if an fpext operation is free (for instance, because
	/// single-precision floating-point numbers are implicitly extended to
	/// double-precision).
	public virtual bool IsFPExtFree(EVT destVT, EVT srcVT)
	{
		return false;
	}

	/// Return true if an fpext operation input to an \p Opcode operation is free
	/// (for instance, because half-precision floating-point numbers are
	/// implicitly extended to float-precision) for an FMA instruction.
	public virtual bool IsFPExtFoldable(MachineInstr mi, int32 opcode, LLT destTy, LLT srcTy) => false;
	/// Return true if an fpext operation input to an \p Opcode operation is free
	/// (for instance, because half-precision floating-point numbers are
	/// implicitly extended to float-precision) for an FMA instruction.
	public virtual bool IsFPExtFoldable(SelectionDAG dag, int32 opcode, EVT destVT, EVT srcVT)
	{
		return IsFPExtFree(destVT, srcVT);
	}

	/// Return true if folding a vector load into ExtVal (a sign, zero, or any
	/// extend node) is profitable.
	public virtual bool IsVectorLoadExtDesirable(SDValue extVal) => false;
	/// Return true if an fneg operation is free to the point where it is never
	/// worthwhile to replace it with a bitwise operation.
	public virtual bool IsFNegFree(EVT type)
	{
		return false;
	}

	/// Return true if an fabs operation is free to the point where it is never
	/// worthwhile to replace it with a bitwise operation.
	public virtual bool IsFAbsFree(EVT type)
	{
		return false;
	}

	/// Return true if it's profitable to narrow operations of type SrcVT to
	/// DestVT. e.g. on x86, it's profitable to narrow from i32 to i8 but not from
	/// i32 to i16.
	public virtual bool IsNarrowingProfitable(SDNode n, EVT srcVT, EVT destVT) => false;
	/// Return true if pulling a binary operation into a select with an identity
	/// constant is profitable. This is the inverse of an IR transform.
	/// Example: X + (Cond ? Y : 0) --> Cond ? (X + Y) : X
	public virtual bool ShouldFoldSelectWithIdentityConstant(int32 binOpcode, EVT type, int32 selectOpcode, SDValue x, SDValue y) => false;
	/// Try to convert an extract element of a vector binary operation into an
	/// extract element followed by a scalar operation.
	public virtual bool ShouldScalarizeBinop(SDValue vecOp) => false;
	/// Return true if extraction of a scalar element from the given vector type
	/// at the given index is cheap. For example, if scalar operations occur on
	/// the same register file as vector operations, then an extract element may
	/// be a sub-register rename rather than an actual instruction.
	public virtual bool IsExtractVecEltCheap(EVT type, int index) => false;
	/// Try to convert math with an overflow comparison into the corresponding DAG
	/// node operation. Targets may want to override this independently of whether
	/// the operation is legal/custom for the given type because it may obscure
	/// matching of other patterns.
	public virtual bool ShouldFormOverflowOp(int32 opcode, EVT type, bool mathUsed)
	{
		// Form it if it is legal.
		if (IsOperationLegal(opcode, type))
			return true;
		// TODO: The default logic is inherited from code in CodeGenPrepare.
		// The opcode should not make a difference by default?
		if (opcode != ISD.UADDO)
			return false;
		// Allow the transform as long as we have an integer type that is not
		// obviously illegal and unsupported and if the math result is used
		// besides the overflow check. On some targets (e.g. SPARC), it is
		// not profitable to form on overflow op if the math result has no
		// concrete users.
		if (type.IsVector)
			return false;
		return mathUsed && (type.IsSimple || !IsOperationExpand(opcode, type));
	}

	/// Return true if the target wants to optimize the mul overflow intrinsic
	/// for the given \p VT.
	public virtual bool ShouldOptimizeMulOverflowWithZeroHighBits(Context context, EVT type) => false;
	/// Return true if it is profitable to use a scalar input to a BUILD_VECTOR
	/// even if the vector itself has multiple uses.
	public virtual bool AggressivelyPreferBuildVectorSources(EVT vecVT) => false;
	/// Return true if creating a shift of the type by the given
	/// amount is not profitable.
	public virtual bool ShouldAvoidTransformToShift(EVT type, int amount) => false;
	/// Should we fold (select_cc seteq (and x, y), 0, 0, A) -> (and (sra (shl x))
	/// A) where y has a single bit set?
	public virtual bool ShouldFoldSelectWithSingleBitTest(EVT type, APInt andMask)
	{
		int shCt = andMask.Width - 1;
		return !ShouldAvoidTransformToShift(type, shCt);
	}

	/// Does this target require the clearing of high-order bits in a register
	/// passed to the fp16 to fp conversion library function.
	public virtual bool ShouldKeepZExtForFP16Conv() => false;
	/// Should we generate fp_to_si_sat and fp_to_ui_sat from type FPVT to type VT
	/// from min(max(fptoi)) saturation patterns.
	public virtual bool ShouldConvertFpToSat(int32 op, EVT fpvt, EVT type) => IsOperationLegalOrCustom(op, type);
	/// Should we prefer selects to doing arithmetic on boolean types
	public virtual bool PreferSelectsOverBooleanArithmetic(EVT type) => false;
	/// True if the target allows transformations of in-bounds pointer
	/// arithmetic that cause out-of-bounds intermediate results.
	public virtual bool CanTransformPtrArithOutOfBounds(IRFunction f, EVT ptrVT) => false;
	/// Get the preferred opcode for FP_TO_XINT nodes.
	/// By default, this checks if the provded operation is an illegal FP_TO_UINT
	/// and if so, checks if FP_TO_SINT is legal or custom for use as a
	/// replacement. If both UINT and SINT conversions are Custom, we choose SINT
	/// by default because that's the right thing on PPC.
	public virtual int32 GetPreferredFPToIntOpcode(int32 op, EVT fromVT, EVT toVT)
	{
		if (IsOperationLegal(op, toVT))
			return op;
		switch (op)
		{
		case ISD.FP_TO_UINT:
			if (IsOperationLegalOrCustom(ISD.FP_TO_SINT, toVT))
				return ISD.FP_TO_SINT;
		case ISD.STRICT_FP_TO_UINT:
			if (IsOperationLegalOrCustom(ISD.STRICT_FP_TO_SINT, toVT))
				return ISD.STRICT_FP_TO_SINT;
		case ISD.VP_FP_TO_UINT:
			if (IsOperationLegalOrCustom(ISD.VP_FP_TO_SINT, toVT))
				return ISD.VP_FP_TO_SINT;
		default:
			break;
		}
		return op;
	}

	/// Returns true if it's profitable to allow merging store of loads when there
	/// are functions calls between the load and the store.
	public virtual bool ShouldMergeStoreOfLoadsOverCall(EVT unused1, EVT unused2) => true;
	/// Return true if the extension represented by \p I is free.
	/// \pre \p I is a sign, zero, or fp extension and
	///      is[Z|FP]ExtFree of the related types is not true.
	public virtual bool IsExtFreeImpl(Instruction i) => false;
	/// Returns true by value, base pointer and offset pointer and addressing mode
	/// by reference if the node's address can be legally represented as
	/// pre-indexed load / store address.
	public virtual bool GetPreIndexedAddressParts(SDNode unused1, ref SDValue unused2, ref SDValue unused3, ref MemIndexedMode unused4, SelectionDAG unused5) => false;
	/// Returns true by value, base pointer and offset pointer and addressing mode
	/// by reference if this node can be combined with a load / store to form a
	/// post-indexed load / store.
	public virtual bool GetPostIndexedAddressParts(SDNode unused1, SDNode unused2, ref SDValue unused3, ref SDValue unused4, ref MemIndexedMode unused5, SelectionDAG unused6) => false;
	/// Returns true if the specified base+offset is a legal indexed addressing
	/// mode for this target. \p MI is the load or store instruction that is being
	/// considered for transformation.
	public virtual bool IsIndexingLegal(MachineInstr mi, Register baseValue, Register offset, bool isPre, MachineRegisterInfo mri) => false;
	/// Target hook to do target-specific const optimization, which is called by
	/// ShrinkDemandedConstant. This function should return true if the target
	/// doesn't want ShrinkDemandedConstant to further optimize the constant.
	public virtual bool TargetShrinkDemandedConstant(SDValue op, APInt demandedBits, APInt demandedElts, ref TargetLoweringOpt tlo) => false;
	/// Return true if the target supports simplifying demanded vector elements by
	/// converting them to undefs.
	public virtual bool ShouldSimplifyDemandedVectorElts(SDValue op, ref TargetLoweringOpt tlo) => true;
	/// Returns true if the given Opc is considered a canonical constant for the
	/// target, which should not be transformed back into a BUILD_VECTOR.
	public virtual bool IsTargetCanonicalConstantNode(SDValue op) => (op.Opcode == ISD.SPLAT_VECTOR) || (op.Opcode == ISD.SPLAT_VECTOR_PARTS);
	/// Return true if the given select/vselect should be considered canonical and
	/// not be transformed. Currently only used for "vselect (not Cond), N1, N2 ->
	/// vselect Cond, N2, N1".
	public virtual bool IsTargetCanonicalSelect(SDNode n) => false;
	/// Return true if it is profitable to move this shift by a constant amount
	/// through its operand, adjusting any immediate operands as necessary to
	/// preserve semantics. This transformation may not be desirable if it
	/// disrupts a particularly auspicious target-specific tree (e.g. bitfield
	/// extraction in AArch64). By default, it returns true.
	/// @param N the shift node
	/// @param Level the current DAGCombine legalization level.
	public virtual bool IsDesirableToCommuteWithShift(SDNode n, CombineLevel level)
	{
		let shiftLHS = n[0];
		if (!shiftLHS.mNode.HasOneUse)
			return false;
		if ((shiftLHS.Opcode == ISD.SIGN_EXTEND) && !shiftLHS[0].mNode.HasOneUse)
			return false;
		return true;
	}

	/// GlobalISel - return true if it is profitable to move this shift by a
	/// constant amount through its operand, adjusting any immediate operands as
	/// necessary to preserve semantics. This transformation may not be desirable
	/// if it disrupts a particularly auspicious target-specific tree (e.g.
	/// bitfield extraction in AArch64). By default, it returns true.
	/// @param MI the shift instruction
	/// @param IsAfterLegal true if running after legalization.
	public virtual bool IsDesirableToCommuteWithShift(MachineInstr mi, bool isAfterLegal) => true;
	/// GlobalISel - return true if it's profitable to perform the combine:
	/// shl ([sza]ext x), y => zext (shl x, y)
	public virtual bool IsDesirableToPullExtFromShl(MachineInstr mi) => true;
	/// Return AndOrSETCCFoldKind::{AddAnd, ABS} if its desirable to try and
	/// optimize LogicOp(SETCC0, SETCC1). An example (what is implemented as of
	/// writing this) is:
	///    With C as a power of 2 and C != 0 and C != INT_MIN:
	///    AddAnd:
	///     (icmp eq A, C) | (icmp eq A, -C)
	///            -> (icmp eq and(add(A, C), ~(C + C)), 0)
	///     (icmp ne A, C) & (icmp ne A, -C)w
	///            -> (icmp ne and(add(A, C), ~(C + C)), 0)
	///    ABS:
	///     (icmp eq A, C) | (icmp eq A, -C)
	///            -> (icmp eq Abs(A), C)
	///     (icmp ne A, C) & (icmp ne A, -C)w
	///            -> (icmp ne Abs(A), C)
	/// @param LogicOp the logic op
	/// @param SETCC0 the first of the SETCC nodes
	/// @param SETCC0 the second of the SETCC nodes
	public virtual AndOrSETCCFoldKind IsDesirableToCombineLogicOpOfSETCC(SDNode logicOp, SDNode setcc0, SDNode setcc1) => .None;
	/// Return true if it is profitable to combine an XOR of a logical shift
	/// to create a logical shift of NOT. This transformation may not be desirable
	/// if it disrupts a particularly auspicious target-specific tree (e.g.
	/// BIC on ARM/AArch64). By default, it returns true.
	public virtual bool IsDesirableToCommuteXorWithShift(SDNode n) => true;
	/// Return true if the target has native support for the specified value type
	/// and it is 'desirable' to use the type for the given node type. e.g. On x86
	/// i16 is legal, but undesirable since i16 instruction encodings are longer
	/// and some i16 instructions are slow.
	public virtual bool IsTypeDesirableForOp(int unused1, EVT type) => IsTypeLegal(type);
	/// Return true if it is profitable for dag combiner to transform a floating
	/// point op of specified opcode to a equivalent op of an integer
	/// type. e.g. f32 load -> i32 load can be profitable on ARM.
	public virtual bool IsDesirableToTransformToIntegerOp(int unused1, EVT unused2) => false;
	/// This method query the target whether it is beneficial for dag combiner to
	/// promote the specified node. If true, it should return the desired
	/// promotion type by reference.
	public virtual bool IsDesirableToPromoteOp(SDValue unused1, ref EVT unused2) => false;
	public SDValue GetCheaperOrNeutralNegatedExpression(SDValue op, SelectionDAG dag, bool legalOps, bool optForSize,
		NegatibleCost costThreshold = NegatibleCost.Neutral, int depth = 0)
	{
		var cost = NegatibleCost.Expensive;
		let neg = GetNegatedExpression(op, dag, legalOps, optForSize, ref cost, depth);
		if (!neg.IsValid)
			return default;
		if (cost <= costThreshold)
			return neg;
		// Remove the new created node to avoid the side effect to the DAG.
		if (neg.mNode.UseEmpty)
			dag.RemoveDeadNode(neg.mNode);
		return default;
	}

	/// This is the helper function to return the newly negated expression only
	/// when the cost is cheaper.
	public SDValue GetCheaperNegatedExpression(SDValue op, SelectionDAG dag, bool legalOps, bool optForSize,
		int depth = 0) => GetCheaperOrNeutralNegatedExpression(op, dag, legalOps, optForSize, NegatibleCost.Cheaper, depth);
	/// This is the helper function to return the newly negated expression if
	/// the cost is not expensive.
	public SDValue GetNegatedExpression(SDValue op, SelectionDAG dag, bool legalOps, bool optForSize, int depth = 0)
	{
		var cost = NegatibleCost.Expensive;
		return GetNegatedExpression(op, dag, legalOps, optForSize, ref cost, depth);
	}

	/// For most targets, an LLVM type must be broken down into multiple
	/// smaller types. Usually the halves are ordered according to the endianness
	/// but for some platform that would break. So this method will default to
	/// matching the endianness but can be overridden.
	public virtual bool ShouldSplitFunctionArgumentsAsLittleEndian(DataLayout loc) => !loc.mBigEndian;
	/// This callback is invoked when a node result type is illegal for the
	/// target, and the operation was registered to use 'custom' lowering for that
	/// result type.  The target places new result values for the node in Results
	/// (their number and types must exactly match those of the original return
	/// values of the node), or leaves Results empty, which indicates that the
	/// node is not to be custom lowered after all.
	/// If the target has no operations that require custom lowering, it need not
	/// implement this.  The default implementation aborts.
	public virtual void ReplaceNodeResults(SDNode unused1, List<SDValue> unused2, SelectionDAG unused3)
	{
		Runtime.FatalError("ReplaceNodeResults not implemented for this target!");
	}

	/// Indicate whether this target prefers to combine FDIVs with the same
	/// divisor. If the transform should never be done, return zero. If the
	/// transform should be done, return the minimum number of divisor uses
	/// that must exist.
	public virtual int CombineRepeatedFPDivisors() => 0;
	/// Hooks for building estimates in place of slower divisions and square
	/// roots.
	/// Return either a square root or its reciprocal estimate value for the input
	/// operand.
	/// \p Enabled is a ReciprocalEstimate enum with value either 'Unspecified' or
	/// 'Enabled' as set by a potential default override attribute.
	/// If \p RefinementSteps is 'Unspecified', the number of Newton-Raphson
	/// refinement iterations required to generate a sufficient (though not
	/// necessarily IEEE-754 compliant) estimate is returned in that parameter.
	/// The boolean UseOneConstNR output is used to select a Newton-Raphson
	/// algorithm implementation that uses either one or two constants.
	/// The boolean Reciprocal is used to select whether the estimate is for the
	/// square root of the input operand or the reciprocal of its square root.
	/// A target may choose to implement its own refinement within this function.
	/// If that's true, then return '0' as the number of RefinementSteps to avoid
	/// any further refinement of the estimate.
	/// An empty SDValue return means no estimate sequence can be created.
	public virtual SDValue GetSqrtEstimate(SDValue operand, SelectionDAG dag, int enabled, ref int refinementSteps, ref bool useOneConstNR,
		bool reciprocal) => default;
	/// Return a reciprocal estimate value for the input operand.
	/// \p Enabled is a ReciprocalEstimate enum with value either 'Unspecified' or
	/// 'Enabled' as set by a potential default override attribute.
	/// If \p RefinementSteps is 'Unspecified', the number of Newton-Raphson
	/// refinement iterations required to generate a sufficient (though not
	/// necessarily IEEE-754 compliant) estimate is returned in that parameter.
	/// A target may choose to implement its own refinement within this function.
	/// If that's true, then return '0' as the number of RefinementSteps to avoid
	/// any further refinement of the estimate.
	/// An empty SDValue return means no estimate sequence can be created.
	public virtual SDValue GetRecipEstimate(SDValue operand, SelectionDAG dag, int enabled, ref int refinementSteps) => default;
	/// Return a target-dependent result if the input operand is not suitable for
	/// use with a square root estimate calculation.
	public virtual SDValue GetSqrtResultForDenormInput(SDValue operand, SelectionDAG dag) => dag.GetConstantFP(0.0, operand, operand.Type);
	/// Get a pointer to vector element \p Idx located in memory for a vector of
	/// type \p VecVT starting at a base address of \p VecPtr. If \p Idx is out of
	/// bounds the returned pointer is unspecified, but will be within the vector
	/// bounds. \p VecPtr is guaranteed to point to the beginning of a memory
	/// location large enough for the vector.
	public SDValue GetInboundsVectorElementPointer(SelectionDAG dag, SDValue vecPtr, EVT vecVT, SDValue index) => GetVectorElementPointer(dag, vecPtr, vecVT, index,
		.NoUnsignedWrap | .InBounds);
	/// Return true if `X & Y eq/ne 0` is preferable to `X & Y ne/eq Y`
	public virtual bool IsXAndYEqZeroPreferableToXAndYEqY(CondCode unused1, EVT unused2) => true;

	/// Return true if multiple condition registers are available.
	public virtual bool HasMultipleConditionRegisters(EVT type) => false;

	/// How a comparison call says that the comparison is true: compare its result with zero this way. Those of the ARM EABI return a boolean.
	public virtual CondCode GetSoftFloatCmpLibcallPredicate(RTLIB call)
	{
		// Assume libgcc/compiler-rt behavior. Most of the cases are really aliases of each other, and return a 3-way comparison style result of -1, 0, or 1
		// depending on lt/eq/gt.
		switch (call)
		{
		case .OEQ_F32, .OEQ_F64, .OEQ_F128, .OEQ_PPCF128: return .SETEQ;
		case .UNE_F32, .UNE_F64, .UNE_F128, .UNE_PPCF128: return .SETNE;
		case .OGE_F32, .OGE_F64, .OGE_F128, .OGE_PPCF128: return .SETGE;
		case .OLT_F32, .OLT_F64, .OLT_F128, .OLT_PPCF128: return .SETLT;
		case .OLE_F32, .OLE_F64, .OLE_F128, .OLE_PPCF128: return .SETLE;
		case .OGT_F32, .OGT_F64, .OGT_F128, .OGT_PPCF128: return .SETGT;
		case .UO_F32, .UO_F64, .UO_F128, .UO_PPCF128: return .SETNE;
		default: Runtime.FatalError("not a compare libcall");
		}
	}

	/// The width of the elements to count trailing zero elements with.
	public int GetBitWidthForCttzElements(IRType resultType, int count, bool isScalable, bool zeroIsPoison, ConstantRange vscaleRange)
	{
		// Find the smallest "sensible" element type to use for the expansion.
		var range = ConstantRange(APInt(64, (uint64)count));
		if (isScalable)
			range = range.UmulSat(vscaleRange);
		if (zeroIsPoison)
			range = range.Subtract(APInt(64, 1));
		return Math.Max(MathExtras.PowerOf2Ceil(Math.Min(resultType.ScalarType.BitWidth, range.UnsignedMax.ActiveBits)), 8);
	}

	/// Given a set of interconnected phis of type 'from' that are loaded, stored or bitcast to type 'to', whether to convert the set to 'to'.
	public virtual bool ShouldConvertPhiType(IRType from, IRType to) => (from.IsInteger || from.IsFloatingPoint) && (to.IsInteger || to.IsFloatingPoint);
}
