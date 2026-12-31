// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeDAG.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Keeps track of state when getting the sign of a floating-point value as an integer.
struct FloatSignAsInt
{
	public EVT mFloatVT;
	public SDValue mChain;
	public SDValue mFloatPtr;
	public SDValue mIntPtr;
	public MachinePointerInfo mIntPointerInfo;
	public MachinePointerInfo mFloatPointerInfo;
	public SDValue mIntValue;
	public APInt mSignMask;
	public uint8 mSignBit;
}

/// This takes an arbitrary SelectionDAG as input and hacks on it until the target machine can handle it. Operations that the target does
/// not have are expanded, promoted to larger types or done by library calls. All types have to be legal already.
/// This also does a small amount of optimization and recognition of idioms, such as merging setcc and brcond into br_cc.
class SelectionDAGLegalize
{
	TargetMachine mTM;
	TargetLowering mTLI;
	SelectionDAG mDAG;
	/// The set of nodes which have already been legalized. We hold a
	/// reference to it in order to update as necessary on node deletion.
	HashSet<SDNode> mLegalizedNodes;
	/// A set of all the nodes updated during legalization.
	SetVector<SDNode> mUpdatedNodes;

	public this(SelectionDAG dag, HashSet<SDNode> legalizedNodes, SetVector<SDNode> updatedNodes = null)
	{
		mDAG = dag;
		mTM = dag.mTLI.mTM;
		mTLI = dag.mTLI;
		mLegalizedNodes = legalizedNodes;
		mUpdatedNodes = updatedNodes;
	}

	[NoReturn]
	static void NoLibcall(SDNode node)
	{
		CodeGenError.Fatal(scope String("no library function for ")..Append(node.ToString(.. scope .())));
	}

	SDValue CallWithoutArguments(StringView name, SDValue chain, SDLoc loc)
	{
		let call = scope CallLoweringInfo(mDAG);
		call.mLoc = loc;
		call.mChain = chain;
		call.SetLibCallee(CallingConv.cC, mDAG.mContext.VoidType, mDAG.GetExternalSymbol(name, mTLI.GetPointerTy(mDAG.mDataLayout)));
		return mTLI.LowerCallTo(call).chain;
	}

	EVT GetSetCCResultType(EVT type) => mTLI.GetSetCCResultType(mDAG.mDataLayout, type);

	/// Node replacement helpers
	void ReplacedNode(SDNode n)
	{
		mLegalizedNodes.Remove(n);
		if (mUpdatedNodes != null)
			mUpdatedNodes.Add(n);
	}

	void ReplaceNode(SDNode old, SDNode newValue)
	{
		mDAG.ReplaceAllUsesWith(old, newValue);
		if (mUpdatedNodes != null)
			mUpdatedNodes.Add(newValue);
		ReplacedNode(old);
	}

	void ReplaceNode(SDValue old, SDValue newValue)
	{
		mDAG.ReplaceAllUsesWith(old, newValue);
		if (mUpdatedNodes != null)
			mUpdatedNodes.Add(newValue.mNode);
		ReplacedNode(old.mNode);
	}

	void ReplaceNode(SDNode old, Span<SDValue> newValue)
	{
		mDAG.ReplaceAllUsesWith(old, newValue);
		let e = old.NumValues;
		for (int i = 0; i != e; i++)
		{
			if (mUpdatedNodes != null)
				mUpdatedNodes.Add(newValue[i].mNode);
		}
		ReplacedNode(old);
	}

	void ReplaceNodeWithValue(SDValue old, SDValue newValue)
	{
		mDAG.ReplaceAllUsesOfValueWith(old, newValue);
		if (mUpdatedNodes != null)
			mUpdatedNodes.Add(newValue.mNode);
		ReplacedNode(old.mNode);
	}

	/// Helper function that generates an MMO that considers the alignment of the
	/// stack, and the size of the stack object
	static MachineMemOperand GetStackAlignedMMO(SDValue stackPtr, MachineFunction func, bool isObjectScalable)
	{
		let index = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let object = func.mFrame[index];
		LocationSize size = isObjectScalable ? .BeforeOrAfterPointer : .Precise((uint64)object.mSize);
		return func.CreateMemOperand(.FixedStack(func, index), .Store, MachineMemOperand.TypeOf(size), object.mAlign);
	}

	/// Return a vector shuffle operation which
	/// performs the same shuffle in terms of order or result bytes, but on a type
	/// whose vector element type is narrower than the original shuffle type.
	/// e.g. <v4i32> <0, 1, 0, 1> -> v8i16 <0, 1, 2, 3, 0, 1, 2, 3>
	SDValue ShuffleWithNarrowerEltType(EVT nvt, EVT type, SDLoc loc, SDValue n1, SDValue n2, Span<int32> mask)
	{
		let numMaskElts = type.Count;
		let numDestElts = nvt.Count;
		int numEltsGrowth = numDestElts / numMaskElts;
		if (numEltsGrowth == 1)
			return mDAG.GetVectorShuffle(nvt, loc, n1, n2, mask);
		let newMask = scope List<int32>();
		for (int i = 0; i != numMaskElts; i++)
		{
			let idx = mask[i];
			for (int j = 0; j != numEltsGrowth; j++)
			{
				if (idx < 0)
					newMask.Add(-1);
				else
					newMask.Add((int32)((idx * numEltsGrowth) + j));
			}
		}
		return mDAG.GetVectorShuffle(nvt, loc, n1, n2, newMask);
	}

	/// Expands the ConstantFP node to an integer constant or
	/// a load from the constant pool.
	SDValue ExpandConstantFP(ConstantFPSDNode cfp, bool useCP)
	{
		var extend = false;
		SDLoc loc = cfp;
		// If a FP immediate is precise when represented as a float and if the
		// target can do an extending load from float to double, we put it into
		// the constant pool as a float, even if it's is statically typed as a
		// double.  This shrinks FP constants and canonicalizes them for targets where
		// an FP extending load is the same cost as a normal load (such as on the x87
		// fp stack or PPC FP unit).
		var type = cfp.GetType(0);
		var llvmc = cfp.mValue;
		if (!useCP)
			return mDAG.GetConstant(cfp.APFValue.mBits, loc, (type == MVT.f64) ? MVT.i64 : MVT.i32);
		let apf = cfp.APFValue;
		let origVT = type;
		var svt = type;
		// We don't want to shrink SNaNs. Converting the SNaN back to its real type
		// can cause it to be changed into a QNaN on some platforms (e.g. on SystemZ).
		if (!apf.IsSignaling)
		{
			while ((svt != MVT.f32) && (svt != MVT.f16) && (svt != MVT.bf16))
			{
				svt = (MVT)(svt.Simple - 1);
				if (ConstantFPSDNode.IsValueValidForType(svt, apf) && mTLI.IsLoadExtLegal(LoadExtType.ExtLoad, origVT, svt) && mTLI.ShouldShrinkFPConstant(origVT))
				{
					let sType = svt.GetType(mDAG.mContext);
					llvmc = (ConstantFP)ConstantFolding.ConstantFoldCastOperand(.FPTrunc, llvmc, sType, mDAG.mDataLayout);
					type = svt;
					extend = true;
				}
			}
		}
		var cpIdx = mDAG.GetConstantPool(llvmc, mTLI.GetPointerTy(mDAG.mDataLayout));
		let alignment = ((ConstantPoolSDNode)cpIdx.mNode).mAlign;
		if (extend)
		{
			let result = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, origVT, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), type, alignment);
			return result;
		}
		let result = mDAG.GetLoad(origVT, loc, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), alignment);
		return result;
	}

	/// Expands the Constant node to a load from the constant pool.
	SDValue ExpandConstant(ConstantSDNode cp)
	{
		SDLoc loc = cp;
		let type = cp.GetType(0);
		var cpIdx = mDAG.GetConstantPool(cp.mValue, mTLI.GetPointerTy(mDAG.mDataLayout));
		let alignment = ((ConstantPoolSDNode)cpIdx.mNode).mAlign;
		let result = mDAG.GetLoad(type, loc, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), alignment);
		return result;
	}

	SDValue ExpandINSERTVECTORELT(SDValue op)
	{
		let vec = op[0];
		let val = op[1];
		var idx = op[2];
		SDLoc loc = op;
		if (let insertPos = idx.mNode as ConstantSDNode)
		{
			// SCALAR_TO_VECTOR requires that the type of the value being inserted
			// match the element type of the vector being created, except for
			// integers in which case the inserted value can be over width.
			let eltVT = vec.Type.Scalar;
			if ((val.Type == eltVT) || (eltVT.IsInteger && val.Type.BitsGE(eltVT)))
			{
				let scVec = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, vec.Type, val);
				let numElts = vec.Type.Count;
				// We generate a shuffle of InVec and ScVec, so the shuffle mask
				// should be 0,1,2,3,4,5... with the appropriate element replaced with
				// elt 0 of the RHS.
				let shufOps = scope List<int32>();
				for (int i = 0; i != numElts; i++)
					shufOps.Add((int32)(((uint64)i != insertPos.ZExtValue) ? i : numElts));
				return mDAG.GetVectorShuffle(vec.Type, loc, vec, scVec, shufOps);
			}
		}
		return ExpandInsertToVectorThroughStack(op);
	}

	SDValue OptimizeFloatStore(StoreSDNode st)
	{
		if (!SDPattern.IsNormalStore(st))
			return default;
		// Turn 'store float 1.0, Ptr' -> 'store int 0x12345678, Ptr'
		// FIXME: move this to the DAG Combiner!  Note that we can't regress due
		// to phase ordering between legalized code and the dag combiner.  This
		// probably means that we need to integrate dag combiner and legalizer
		// together.
		// We generally can't do this one for long doubles.
		let chain = st.Chain;
		var ptr = st.BasePtr;
		var value = st.Val;
		let mmoFlags = st.mMMO.mFlags;
		let aaInfo = st.AAInfo;
		SDLoc loc = st;
		// Don't optimise TargetConstantFP
		if (value.Opcode == ISD.TargetConstantFP)
			return default;
		if (let cfp = value.mNode as ConstantFPSDNode)
		{
			if ((cfp.GetType(0) == MVT.f32) && mTLI.IsTypeLegal(MVT.i32))
			{
				let con = mDAG.GetConstant(cfp.APFValue.mBits.ZExtOrTrunc(32), cfp, MVT.i32);
				return mDAG.GetStore(chain, loc, con, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
			}
			if ((cfp.GetType(0) == MVT.f64) && !mTLI.IsFPImmLegal(cfp.APFValue))
			{
				// If this target supports 64-bit registers, do a single 64-bit store.
				if (mTLI.IsTypeLegal(MVT.i64))
				{
					let con = mDAG.GetConstant(cfp.APFValue.mBits.ZExtOrTrunc(64), cfp, MVT.i64);
					return mDAG.GetStore(chain, loc, con, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
				}
				if (mTLI.IsTypeLegal(MVT.i32) && !st.IsVolatile)
				{
					// Otherwise, if the target supports 32-bit registers, use 2 32-bit
					// stores.  If the target supports neither 32- nor 64-bits, this
					// xform is certainly not worth it.
					let intVal = cfp.APFValue.mBits;
					var lo = mDAG.GetConstant(intVal.Trunc(32), loc, MVT.i32);
					var hi = mDAG.GetConstant(intVal.LShr(32).Trunc(32), loc, MVT.i32);
					if (mDAG.mDataLayout.mBigEndian)
						Swap!(lo, hi);
					lo = mDAG.GetStore(chain, loc, lo, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
					ptr = mDAG.GetMemBasePlusOffset(ptr, 4, loc);
					hi = mDAG.GetStore(chain, loc, hi, ptr, st.PointerInfo.WithOffset(4), st.BaseAlign, mmoFlags, aaInfo);
					return mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
				}
			}
		}
		return default;
	}

	void LegalizeStoreOps(SDNode node)
	{
		let st = (StoreSDNode)node;
		let chain = st.Chain;
		var ptr = st.BasePtr;
		SDLoc loc = node;
		let mmoFlags = st.mMMO.mFlags;
		let aaInfo = st.AAInfo;
		if (!st.IsTruncatingStore)
		{
			let optStore = OptimizeFloatStore(st).mNode;
			if (optStore != null)
			{
				ReplaceNode(st, optStore);
				return;
			}
			var value = st.Val;
			let type = value.SimpleType;
			switch (mTLI.GetOperationAction(ISD.STORE, type))
			{
			case .Legal:
				// If this is an unaligned store and the target doesn't support it,
				// expand it.
				let memVT = st.mMemoryVT;
				if (!mTLI.AllowsMemoryAccessForAlignment(mDAG.mContext, mDAG.mDataLayout, memVT, st.mMMO))
				{
					let result = mTLI.ExpandUnalignedStore(st, mDAG);
					ReplaceNode(SDValue(st, 0), result);
				}
				else
				{
				}
			case .Custom:
				let res = mTLI.LowerOperation(SDValue(node, 0), mDAG);
				if (res.IsValid && (res != SDValue(node, 0)))
					ReplaceNode(SDValue(node, 0), res);
				return;
			case .Promote:
				let nvt = mTLI.GetTypeToPromoteTo(ISD.STORE, type);
				value = mDAG.GetNode(ISD.BITCAST, loc, nvt, value);
				let result = mDAG.GetStore(chain, loc, value, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
				ReplaceNode(SDValue(node, 0), result);
			default:
				Runtime.FatalError("This action is not supported yet!");
			}
			return;
		}
		var value = st.Val;
		let stVT = st.mMemoryVT;
		let stWidth = stVT.Bits;
		let stSize = stVT.StoreSizeInBits;
		if (stWidth != stSize)
		{
			// Promote to a byte-sized store with upper bits zero if not
			// storing an integral number of bytes.  For example, promote
			// TRUNCSTORE:i1 X -> TRUNCSTORE:i8 (and X, 1)
			let nvt = EVT.Integer(stSize);
			value = mDAG.GetZeroExtendInReg(value, loc, stVT);
			let result = mDAG.GetTruncStore(chain, loc, value, ptr, st.PointerInfo, nvt, st.BaseAlign, mmoFlags, aaInfo);
			ReplaceNode(SDValue(node, 0), result);
		}
		else if (!stVT.IsVector && !MathExtras.IsPowerOf2((uint64)stWidth))
		{
			// If not storing a power-of-2 number of bits, expand as two stores.
			int stWidthBits = stWidth;
			let logStWidth = MathExtras.Log2((uint32)stWidthBits);
			int roundWidth = 1 << logStWidth;
			int extraWidth = stWidthBits - roundWidth;
			let roundVT = EVT.Integer(roundWidth);
			let extraVT = EVT.Integer(extraWidth);
			SDValue lo = default;
			SDValue hi = default;
			int incrementSize = 0;
			if (!mDAG.mDataLayout.mBigEndian)
			{
				// TRUNCSTORE:i24 X -> TRUNCSTORE:i16 X, TRUNCSTORE@+2:i8 (srl X, 16)
				// Store the bottom RoundWidth bits.
				lo = mDAG.GetTruncStore(chain, loc, value, ptr, st.PointerInfo, roundVT, st.BaseAlign, mmoFlags, aaInfo);
				// Store the remaining ExtraWidth bits.
				incrementSize = roundWidth / 8;
				ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)incrementSize, loc);
				hi = mDAG.GetNode(ISD.SRL, loc, value.Type, value, mDAG.GetShiftAmountConstant((uint64)roundWidth, value.Type, loc));
				hi = mDAG.GetTruncStore(chain, loc, hi, ptr, st.PointerInfo.WithOffset(incrementSize), extraVT, st.BaseAlign, mmoFlags, aaInfo);
			}
			else
			{
				// Big endian - avoid unaligned stores.
				// TRUNCSTORE:i24 X -> TRUNCSTORE:i16 (srl X, 8), TRUNCSTORE@+2:i8 X
				// Store the top RoundWidth bits.
				hi = mDAG.GetNode(ISD.SRL, loc, value.Type, value, mDAG.GetShiftAmountConstant((uint64)extraWidth, value.Type, loc));
				hi = mDAG.GetTruncStore(chain, loc, hi, ptr, st.PointerInfo, roundVT, st.BaseAlign, mmoFlags, aaInfo);
				// Store the remaining ExtraWidth bits.
				incrementSize = roundWidth / 8;
				ptr = mDAG.GetNode(ISD.ADD, loc, ptr.Type, ptr, mDAG.GetConstant((uint64)incrementSize, loc, ptr.Type));
				lo = mDAG.GetTruncStore(chain, loc, value, ptr, st.PointerInfo.WithOffset(incrementSize), extraVT, st.BaseAlign, mmoFlags, aaInfo);
			}
			// The order of the stores doesn't matter.
			let result = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo, hi);
			ReplaceNode(SDValue(node, 0), result);
		}
		else
		{
			switch (mTLI.GetTruncStoreAction(st.Val.Type, stVT))
			{
			case .Legal:
				let memVT = st.mMemoryVT;
				// If this is an unaligned store and the target doesn't support it,
				// expand it.
				if (!mTLI.AllowsMemoryAccessForAlignment(mDAG.mContext, mDAG.mDataLayout, memVT, st.mMMO))
				{
					let result = mTLI.ExpandUnalignedStore(st, mDAG);
					ReplaceNode(SDValue(st, 0), result);
				}
			case .Custom:
				let res = mTLI.LowerOperation(SDValue(node, 0), mDAG);
				if (res.IsValid && (res != SDValue(node, 0)))
					ReplaceNode(SDValue(node, 0), res);
				return;
			case .Expand:
				SDValue result = default;
				// TRUNCSTORE:i16 i32 -> STORE i16
				if (mTLI.IsTypeLegal(stVT))
				{
					value = mDAG.GetNode(ISD.TRUNCATE, loc, stVT, value);
					result = mDAG.GetStore(chain, loc, value, ptr, st.PointerInfo, st.BaseAlign, mmoFlags, aaInfo);
				}
				else
				{
					// The in-memory type isn't legal. Truncate to the type it would promote
					// to, and then do a truncstore.
					value = mDAG.GetNode(ISD.TRUNCATE, loc, mTLI.GetTypeToTransformTo(stVT), value);
					result = mDAG.GetTruncStore(chain, loc, value, ptr, st.PointerInfo, stVT, st.BaseAlign, mmoFlags, aaInfo);
				}
				ReplaceNode(SDValue(node, 0), result);
			default:
				Runtime.FatalError("This action is not supported yet!");
			}
		}
	}

	void LegalizeLoadOps(SDNode node)
	{
		let ld = (LoadSDNode)node;
		var chain = ld.Chain;
		// The chain.
		var ptr = ld.BasePtr;
		// The base pointer.
		SDValue value = default;
		// The value returned by the load op.
		SDLoc loc = node;
		let extType = ld.ExtensionType;
		if (extType == LoadExtType.NonExtLoad)
		{
			let type = node.GetSimpleType(0);
			var rVal = SDValue(node, 0);
			var rChain = SDValue(node, 1);
			switch (mTLI.GetOperationAction(node.mOpcode, type))
			{
			case .Legal:
				let memVT = ld.mMemoryVT;
				// If this is an unaligned load and the target doesn't support it,
				// expand it.
				if (!mTLI.AllowsMemoryAccessForAlignment(mDAG.mContext, mDAG.mDataLayout, memVT, ld.mMMO))
					(rVal, rChain) = mTLI.ExpandUnalignedLoad(ld, mDAG);
			case .Custom:
				let res = mTLI.LowerOperation(rVal, mDAG);
				if (res.IsValid)
				{
					rVal = res;
					rChain = res.GetValue(1);
				}
			case .Promote:
				let nvt = mTLI.GetTypeToPromoteTo(node.mOpcode, type);
				// If the range metadata type does not match the legalized memory
				// operation type, remove the range metadata.
				let md = ld.Ranges;
				if (md != null)
				{
					let lower = (ConstantInt)((ValueAsMetadata)md.mOperands[0]).mValue;
					if ((lower.mValue.Width != nvt.ScalarBits) || !nvt.IsInteger)
						ld.mMMO.mRanges = null;
				}
				let res = mDAG.GetLoad(nvt, loc, chain, ptr, ld.mMMO);
				rVal = mDAG.GetNode(ISD.BITCAST, loc, type, res);
				rChain = res.GetValue(1);
			default:
				Runtime.FatalError("This action is not supported yet!");
			}
			if (rChain.mNode != node)
			{
				mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 0), rVal);
				mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 1), rChain);
				if (mUpdatedNodes != null)
				{
					mUpdatedNodes.Add(rVal.mNode);
					mUpdatedNodes.Add(rChain.mNode);
				}
				ReplacedNode(node);
			}
			return;
		}
		let srcVT = ld.mMemoryVT;
		let srcWidth = srcVT.Bits;
		let mmoFlags = ld.mMMO.mFlags;
		let aaInfo = ld.AAInfo;
		if ((srcWidth != srcVT.StoreSizeInBits) && ((srcVT != MVT.i1) ||
			(mTLI.GetLoadExtAction(extType, node.GetType(0), MVT.i1) == .Promote)))
		{
			// Promote to a byte-sized load if not loading an integral number of
			// bytes.  For example, promote EXTLOAD:i20 -> EXTLOAD:i24.
			int newWidth = srcVT.StoreSizeInBits;
			let nvt = EVT.Integer(newWidth);
			SDValue ch = default;
			// The extra bits are guaranteed to be zero, since we stored them that
			// way.  A zext load from NVT thus automatically gives zext from SrcVT.
			let newExtType = (extType == LoadExtType.ZExtLoad) ? LoadExtType.ZExtLoad : LoadExtType.ExtLoad;
			var result = mDAG.GetExtLoad(newExtType, loc, node.GetType(0), chain, ptr, ld.PointerInfo, nvt, ld.BaseAlign, mmoFlags, aaInfo);
			ch = result.GetValue(1);
			// The chain.
			if (extType == LoadExtType.SExtLoad)
				result = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, result.Type, result, mDAG.GetValueType(srcVT));
			else if ((extType == LoadExtType.ZExtLoad) || (nvt == result.Type))
				result = mDAG.GetNode(ISD.AssertZext, loc, result.Type, result, mDAG.GetValueType(srcVT));
			value = result;
			chain = ch;
		}
		else if (!MathExtras.IsPowerOf2((uint64)srcWidth))
		{
			// If not loading a power-of-2 number of bits, expand as two loads.
			int srcWidthBits = srcWidth;
			let logSrcWidth = MathExtras.Log2((uint32)srcWidthBits);
			int roundWidth = 1 << logSrcWidth;
			int extraWidth = srcWidthBits - roundWidth;
			let roundVT = EVT.Integer(roundWidth);
			let extraVT = EVT.Integer(extraWidth);
			SDValue lo = default;
			SDValue hi = default;
			SDValue ch = default;
			int incrementSize = 0;
			if (!mDAG.mDataLayout.mBigEndian)
			{
				// EXTLOAD:i24 -> ZEXTLOAD:i16 | (shl EXTLOAD@+2:i8, 16)
				// Load the bottom RoundWidth bits.
				lo = mDAG.GetExtLoad(LoadExtType.ZExtLoad, loc, node.GetType(0), chain, ptr, ld.PointerInfo, roundVT, ld.BaseAlign, mmoFlags, aaInfo);
				// Load the remaining ExtraWidth bits.
				incrementSize = roundWidth / 8;
				ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)incrementSize, loc);
				hi = mDAG.GetExtLoad(extType, loc, node.GetType(0), chain, ptr, ld.PointerInfo.WithOffset(incrementSize), extraVT, ld.BaseAlign, mmoFlags, aaInfo);
				// Build a factor node to remember that this load is independent of
				// the other one.
				ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
				// Move the top bits to the right place.
				hi = mDAG.GetNode(ISD.SHL, loc, hi.Type, hi, mDAG.GetShiftAmountConstant((uint64)roundWidth, hi.Type, loc));
				// Join the hi and lo parts.
				value = mDAG.GetNode(ISD.OR, loc, node.GetType(0), lo, hi);
			}
			else
			{
				// Big endian - avoid unaligned loads.
				// EXTLOAD:i24 -> (shl EXTLOAD:i16, 8) | ZEXTLOAD@+2:i8
				// Load the top RoundWidth bits.
				hi = mDAG.GetExtLoad(extType, loc, node.GetType(0), chain, ptr, ld.PointerInfo, roundVT, ld.BaseAlign, mmoFlags, aaInfo);
				// Load the remaining ExtraWidth bits.
				incrementSize = roundWidth / 8;
				ptr = mDAG.GetMemBasePlusOffset(ptr, (uint64)incrementSize, loc);
				lo = mDAG.GetExtLoad(LoadExtType.ZExtLoad, loc, node.GetType(0), chain, ptr, ld.PointerInfo.WithOffset(incrementSize), extraVT, ld.BaseAlign, mmoFlags,
					aaInfo);
				// Build a factor node to remember that this load is independent of
				// the other one.
				ch = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
				// Move the top bits to the right place.
				hi = mDAG.GetNode(ISD.SHL, loc, hi.Type, hi, mDAG.GetShiftAmountConstant((uint64)extraWidth, hi.Type, loc));
				// Join the hi and lo parts.
				value = mDAG.GetNode(ISD.OR, loc, node.GetType(0), lo, hi);
			}
			chain = ch;
		}
		else
		{
			var isCustom = false;
			switch (mTLI.GetLoadExtAction(extType, node.GetType(0), srcVT.Simple))
			{
			case .Custom:
				isCustom = true;
				fallthrough;
			case .Legal:
				value = SDValue(node, 0);
				chain = SDValue(node, 1);
				if (isCustom)
				{
					let res = mTLI.LowerOperation(SDValue(node, 0), mDAG);
					if (res.IsValid)
					{
						value = res;
						chain = res.GetValue(1);
					}
				}
				else
				{
					// If this is an unaligned load and the target doesn't support it,
					// expand it.
					let memVT = ld.mMemoryVT;
					if (!mTLI.AllowsMemoryAccess(mDAG.mContext, mDAG.mDataLayout, memVT, ld.mMMO))
						(value, chain) = mTLI.ExpandUnalignedLoad(ld, mDAG);
				}
			case .Expand:
				let destVT = node.GetType(0);
				if (!mTLI.IsLoadExtLegal(LoadExtType.ExtLoad, destVT, srcVT))
				{
					// If the source type is not legal, see if there is a legal extload to
					// an intermediate type that we can then extend further.
					let loadVT = mTLI.GetRegisterType(srcVT.Simple);
					if ((loadVT.IsFloatingPoint == srcVT.IsFloatingPoint) && (mTLI.IsTypeLegal(srcVT) || mTLI.IsLoadExtLegal(extType, loadVT, srcVT)))
					{
						// If we are loading a legal type, this is a non-extload followed by a
						// full extend.
						let midExtType = (loadVT == srcVT) ? LoadExtType.NonExtLoad : extType;
						let load = mDAG.GetExtLoad(midExtType, loc, loadVT, chain, ptr, srcVT, ld.mMMO);
						int32 extendOp = SDPattern.GetExtForLoadExtType(srcVT.IsFloatingPoint, extType);
						value = mDAG.GetNode(extendOp, loc, node.GetType(0), load);
						chain = load.GetValue(1);
						break;
					}
					// Handle the special case of fp16 extloads. EXTLOAD doesn't have the
					// normal undefined upper bits behavior to allow using an in-reg extend
					// with the illegal FP type, so load as an integer and do the
					// from-integer conversion.
					let svt = srcVT.Scalar;
					if ((svt == MVT.f16) || (svt == MVT.bf16))
					{
						let iSrcVT = srcVT.ChangeTypeToInteger();
						let iDestVT = destVT.ChangeTypeToInteger();
						let iLoadVT = mTLI.GetRegisterType(iDestVT.Simple);
						let result = mDAG.GetExtLoad(LoadExtType.ZExtLoad, loc, iLoadVT, chain, ptr, iSrcVT, ld.mMMO);
						value = mDAG.GetNode((svt == MVT.f16) ? ISD.FP16_TO_FP : ISD.BF16_TO_FP, loc, destVT, result);
						chain = result.GetValue(1);
						break;
					}
				}
				// FIXME: This does not work for vectors on most targets.  Sign-
				// and zero-extend operations are currently folded into extending
				// loads, whether they are legal or not, and then we end up here
				// without any support for legalizing them.
				// Turn the unsupported load into an EXTLOAD followed by an
				// explicit zero/sign extend inreg.
				let result = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, node.GetType(0), chain, ptr, srcVT, ld.mMMO);
				SDValue valRes = default;
				if (extType == LoadExtType.SExtLoad)
					valRes = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, result.Type, result, mDAG.GetValueType(srcVT));
				else
					valRes = mDAG.GetZeroExtendInReg(result, loc, srcVT);
				value = valRes;
				chain = result.GetValue(1);
			default:
				Runtime.FatalError("This action is not supported yet!");
			}
		}
		// Since loads produce two values, make sure to remember that we legalized
		// both of them.
		if (chain.mNode != node)
		{
			mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 0), value);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 1), chain);
			if (mUpdatedNodes != null)
			{
				mUpdatedNodes.Add(value.mNode);
				mUpdatedNodes.Add(chain.mNode);
			}
			ReplacedNode(node);
		}
	}

	/// Return a legal replacement for the given operation, with all legal operands.
	public void LegalizeOp(SDNode node)
	{
		var node;
		// Allow illegal target nodes and illegal registers.
		if ((node.mOpcode == ISD.TargetConstant) || (node.mOpcode == ISD.Register))
			return;
		// Figure out the correct action; the way to query this varies by opcode
		LegalizeAction action = .Legal;
		var simpleFinishLegalizing = true;
		switch (node.mOpcode)
		{
		case ISD.POISON:
			// TODO: Currently, POISON is being lowered to UNDEF here. However, there is
			// an open concern that this transformation may not be ideal, as targets
			// should ideally handle POISON directly. Changing this behavior would
			// require adding support for POISON in TableGen, which is a large change.
			// Additionally, many existing test cases rely on the current behavior
			// (e.g., llvm/test/CodeGen/PowerPC/vec_shuffle.ll). A broader discussion
			// and incremental changes might be needed to properly support POISON
			// without breaking existing targets and tests.
			let undefNode = mDAG.GetUndef(node.GetType(0));
			ReplaceNode(node, undefNode.mNode);
			return;
		case ISD.INTRINSIC_W_CHAIN, ISD.INTRINSIC_WO_CHAIN, ISD.INTRINSIC_VOID, ISD.STACKSAVE, ISD.STACKADDRESS:
			action = mTLI.GetOperationAction(node.mOpcode, MVT.Other);
		case ISD.GET_DYNAMIC_AREA_OFFSET:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
		case ISD.VAARG:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			if (action != .Promote)
				action = mTLI.GetOperationAction(node.mOpcode, MVT.Other);
		case ISD.SET_FPENV, ISD.SET_FPMODE:
			action = mTLI.GetOperationAction(node.mOpcode, node[1].Type);
		case ISD.FP_TO_FP16, ISD.FP_TO_BF16, ISD.SINT_TO_FP, ISD.UINT_TO_FP, ISD.EXTRACT_VECTOR_ELT, ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			action = mTLI.GetOperationAction(node.mOpcode, node[0].Type);
		case ISD.STRICT_FP_TO_FP16, ISD.STRICT_FP_TO_BF16, ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.STRICT_LRINT, ISD.STRICT_LLRINT,
			ISD.STRICT_LROUND, ISD.STRICT_LLROUND:
			action = mTLI.GetOperationAction(node.mOpcode, node[1].Type);
		case ISD.SIGN_EXTEND_INREG:
			let innerType = ((VTSDNode)node[1].mNode).mVT;
			action = mTLI.GetOperationAction(node.mOpcode, innerType);
		case ISD.ATOMIC_STORE:
			action = mTLI.GetOperationAction(node.mOpcode, node[1].Type);
		case ISD.SELECT_CC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.SETCC, ISD.SETCCCARRY, ISD.VP_SETCC, ISD.BR_CC:
			int32 opc = node.mOpcode;
			int32 ccOperand = (opc == ISD.SELECT_CC) ? 4 : ((opc == ISD.STRICT_FSETCC) ? 3 : ((opc == ISD.STRICT_FSETCCS) ? 3 : ((opc == ISD.SETCCCARRY) ?
				3 : (((opc == ISD.SETCC) || (opc == ISD.VP_SETCC)) ? 2 : 1))));
			int32 compareOperand = (opc == ISD.BR_CC) ? 2 : ((opc == ISD.STRICT_FSETCC) ? 1 : ((opc == ISD.STRICT_FSETCCS) ? 1 : 0));
			let opVT = node[compareOperand].SimpleType;
			let ccCode = ((CondCodeSDNode)node[ccOperand].mNode).mCondition;
			action = mTLI.GetCondCodeAction(ccCode, opVT);
			if (action == .Legal)
			{
				if (node.mOpcode == ISD.SELECT_CC)
					action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
				else
					action = mTLI.GetOperationAction(node.mOpcode, opVT);
			}
		case ISD.LOAD, ISD.STORE:
			simpleFinishLegalizing = false;
		case ISD.CALLSEQ_START, ISD.CALLSEQ_END:
			simpleFinishLegalizing = false;
		case ISD.EXTRACT_ELEMENT, ISD.GET_ROUNDING, ISD.MERGE_VALUES, ISD.EH_RETURN, ISD.FRAME_TO_ARGS_OFFSET, ISD.EH_DWARF_CFA, ISD.EH_SJLJ_SETJMP,
			ISD.EH_SJLJ_LONGJMP, ISD.EH_SJLJ_SETUP_DISPATCH:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			if (action == .Legal)
				action = .Expand;
		case ISD.INIT_TRAMPOLINE, ISD.ADJUST_TRAMPOLINE, ISD.FRAMEADDR, ISD.RETURNADDR, ISD.ADDROFRETURNADDR, ISD.SPONENTRY:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			if (action == .Legal)
				action = .Custom;
		case ISD.CLEAR_CACHE:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
		case ISD.READCYCLECOUNTER, ISD.READSTEADYCOUNTER:
			action = mTLI.GetOperationAction(node.mOpcode, MVT.i64);
		case ISD.READ_REGISTER, ISD.WRITE_REGISTER:
			action = .Legal;
		case ISD.UBSANTRAP:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			if (action == .Expand)
			{
				// replace ISD::UBSANTRAP with ISD::TRAP
				SDValue newVal = default;
				newVal = mDAG.GetNode(ISD.TRAP, node, node.mTypes, node[0]);
				ReplaceNode(node, newVal.mNode);
				LegalizeOp(newVal.mNode);
				return;
			}
		case ISD.DEBUGTRAP:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
			if (action == .Expand)
			{
				// replace ISD::DEBUGTRAP with ISD::TRAP
				SDValue newVal = default;
				newVal = mDAG.GetNode(ISD.TRAP, node, node.mTypes, node[0]);
				ReplaceNode(node, newVal.mNode);
				LegalizeOp(newVal.mNode);
				return;
			}
		case ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.SSHLSAT, ISD.USHLSAT, ISD.SCMP, ISD.UCMP, ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT, ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			int scale = (int)node.GetConstantOperand(2);
			action = mTLI.GetFixedPointOperationAction(node.mOpcode, node.GetType(0), scale);
		case ISD.MSCATTER:
			action = mTLI.GetOperationAction(node.mOpcode, ((MaskedScatterSDNode)node).Val.Type);
		case ISD.MSTORE:
			action = mTLI.GetOperationAction(node.mOpcode, ((MaskedStoreSDNode)node).Val.Type);
		case ISD.VP_SCATTER:
			action = mTLI.GetOperationAction(node.mOpcode, ((VPGatherScatterSDNode)node).Value().Type);
		case ISD.VP_STORE:
			action = mTLI.GetOperationAction(node.mOpcode, ((VPLoadStoreSDNode)node).Val.Type);
		case ISD.EXPERIMENTAL_VP_STRIDED_STORE:
			action = mTLI.GetOperationAction(node.mOpcode, ((VPLoadStoreSDNode)node).Value().Type);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM, ISD.IS_FPCLASS:
			action = mTLI.GetOperationAction(node.mOpcode, node[0].Type);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL, ISD.VP_REDUCE_FADD, ISD.VP_REDUCE_FMUL, ISD.VP_REDUCE_ADD, ISD.VP_REDUCE_MUL, ISD.VP_REDUCE_AND,
			ISD.VP_REDUCE_OR, ISD.VP_REDUCE_XOR, ISD.VP_REDUCE_SMAX, ISD.VP_REDUCE_SMIN, ISD.VP_REDUCE_UMAX, ISD.VP_REDUCE_UMIN, ISD.VP_REDUCE_FMAX,
			ISD.VP_REDUCE_FMIN, ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM, ISD.VP_REDUCE_SEQ_FADD, ISD.VP_REDUCE_SEQ_FMUL:
			action = mTLI.GetOperationAction(node.mOpcode, node[1].Type);
		case ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF:
			action = mTLI.GetOperationAction(node.mOpcode, node[0].Type);
		case ISD.EXPERIMENTAL_VECTOR_HISTOGRAM:
			action = mTLI.GetOperationAction(node.mOpcode, ((MaskedHistogramSDNode)node).Index.Type);
		default:
			if ((node.mOpcode >= ISD.BUILTIN_OP_END) || (node.mOpcode < 0))
				action = mTLI.GetCustomOperationAction(node);
			else
				action = mTLI.GetOperationAction(node.mOpcode, node.GetType(0));
		}
		if (simpleFinishLegalizing)
		{
			var newNode = node;
			switch (node.mOpcode)
			{
			case ISD.SHL, ISD.SRL, ISD.SRA, ISD.ROTL, ISD.ROTR, ISD.SSHLSAT, ISD.USHLSAT:
				// Legalizing shifts/rotates requires adjusting the shift amount
				// to the appropriate width.
				let op0 = node[0];
				let op1 = node[1];
				if (!op1.Type.IsVector)
				{
					let sao = mDAG.GetShiftAmountOperand(op0.Type, op1);
					// The getShiftAmountOperand() may create a new operand node or
					// return the existing one. If new operand is created we need
					// to update the parent node.
					// Do not try to legalize SAO here! It will be automatically legalized
					// in the next round.
					if (sao != op1)
						newNode = mDAG.UpdateNodeOperands(node, op0, sao);
				}
			case ISD.FSHL, ISD.FSHR, ISD.SRL_PARTS, ISD.SRA_PARTS, ISD.SHL_PARTS:
				// Legalizing shifts/rotates requires adjusting the shift amount
				// to the appropriate width.
				let op0 = node[0];
				let op1 = node[1];
				let op2 = node[2];
				if (!op2.Type.IsVector)
				{
					let sao = mDAG.GetShiftAmountOperand(op0.Type, op2);
					// The getShiftAmountOperand() may create a new operand node or
					// return the existing one. If new operand is created we need
					// to update the parent node.
					if (sao != op2)
						newNode = mDAG.UpdateNodeOperands(node, op0, op1, sao);
				}
			default:
				break;
			}
			if (newNode != node)
			{
				ReplaceNode(node, newNode);
				node = newNode;
			}
			switch (action)
			{
			case .Legal:
				return;
			case .Custom:
				// FIXME: The handling for custom lowering with multiple results is
				// a complete mess.
				let res = mTLI.LowerOperation(SDValue(node, 0), mDAG);
				if (res.IsValid)
				{
					if (!((res.mNode != node) || (res.mResNo != 0)))
						return;
					if (node.NumValues == 1)
					{
						// Verify the new types match the original. Glue is waived because
						// ISD::ADDC can be legalized by replacing Glue with an integer type.
						// We can just directly replace this node with the lowered value.
						ReplaceNode(SDValue(node, 0), res);
						return;
					}
					let resultVals = scope List<SDValue>();
					let e = node.NumValues;
					for (int i = 0; i != e; i++)
					{
						// Verify the new types match the original. Glue is waived because
						// ISD::ADDC can be legalized by replacing Glue with an integer type.
						resultVals.Add(res.GetValue(i));
					}
					ReplaceNode(node, resultVals);
					return;
				}
				fallthrough;
			case .Expand:
				if (ExpandNode(node))
					return;
				fallthrough;
			case .LibCall:
				ConvertNodeToLibcall(node);
				return;
			case .Promote:
				PromoteNode(node);
				return;
			}
		}
		switch (node.mOpcode)
		{
		case ISD.CALLSEQ_START, ISD.CALLSEQ_END:
			break;
		case ISD.LOAD:
			return LegalizeLoadOps(node);
		case ISD.STORE:
			return LegalizeStoreOps(node);
		default:
			Runtime.FatalError("Do not know how to legalize this operator!");
		}
	}

	SDValue ExpandExtractFromVectorThroughStack(SDValue op)
	{
		let vec = op[0];
		let idx = op[1];
		SDLoc loc = op;
		// Before we generate a new store to a temporary stack slot, see if there is
		// already one that we can use. There often is because when we scalarize
		// vector operations (using SelectionDAG::UnrollVectorOp for example) a whole
		// series of EXTRACT_VECTOR_ELT nodes are generated, one for each element in
		// the vector. If all are expanded here, we don't want one store per vector
		// element.
		// Caches for hasPredecessorHelper
		let visited = scope HashSet<SDNode>();
		let worklist = scope List<SDNode>();
		visited.Add(op.mNode);
		worklist.Add(idx.mNode);
		SDValue stackPtr = default;
		SDValue ch = default;
		for (let user in vec.mNode.Users)
		{
			if (let st = user as StoreSDNode)
			{
				if (st.IsIndexed || st.IsTruncatingStore || (st.Val != vec))
					continue;
				// Make sure that nothing else could have stored into the destination of
				// this store.
				if (!SDPattern.ReachesChainWithoutSideEffects(st.Chain, mDAG.EntryNode))
					continue;
				// If the index is dependent on the store we will introduce a cycle when
				// creating the load (the load uses the index, and by replacing the chain
				// we will make the index dependent on the load). Also, the store might be
				// dependent on the extractelement and introduce a cycle when creating
				// the load.
				if (SDNode.HasPredecessorHelper(st, visited, worklist) || st.HasPredecessor(op.mNode))
					continue;
				stackPtr = st.BasePtr;
				ch = SDValue(st, 0);
				break;
			}
		}
		let vecVT = vec.Type;
		if (ch.mNode == null)
		{
			// Store the value to a temporary stack slot, then LOAD the returned part.
			stackPtr = mDAG.CreateStackTemporary(vecVT);
			let storeMMO = GetStackAlignedMMO(stackPtr, mDAG.mMF, vecVT.IsScalableVector);
			ch = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, storeMMO);
		}
		SDValue newLoad = default;
		let elementAlignment = Math.Min(((StoreSDNode)ch.mNode).Align, mDAG.mDataLayout.PreferredAlign(op.Type.GetType(mDAG.mContext)));
		if (op.Type.IsVector)
		{
			stackPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, vecVT, op.Type, idx);
			newLoad = mDAG.GetLoad(op.Type, loc, ch, stackPtr, MachinePointerInfo(), elementAlignment);
		}
		else
		{
			stackPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, vecVT, idx);
			newLoad = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, op.Type, ch, stackPtr, MachinePointerInfo(), vecVT.Scalar, elementAlignment);
		}
		// Replace the chain going out of the store, by the one out of the load.
		mDAG.ReplaceAllUsesOfValueWith(ch, SDValue(newLoad.mNode, 1));
		// We introduced a cycle though, so update the loads operands, making sure
		// to use the original store's chain as an incoming chain.
		let newLoadOperands = scope List<SDValue>(newLoad.mNode.Operands);
		newLoadOperands[0] = ch;
		newLoad = SDValue(mDAG.UpdateNodeOperands(newLoad.mNode, newLoadOperands), 0);
		return newLoad;
	}

	SDValue ExpandInsertToVectorThroughStack(SDValue op)
	{
		let vec = op[0];
		let part = op[1];
		var idx = op[2];
		SDLoc loc = op;
		// Store the value to a temporary stack slot, then LOAD the returned part.
		let vecVT = vec.Type;
		let partVT = part.Type;
		let stackPtr = mDAG.CreateStackTemporary(vecVT);
		let fi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, fi);
		// First store the whole vector.
		let baseVecAlignment = mDAG.mMF.mFrame[fi].mAlign;
		var ch = mDAG.GetStore(mDAG.EntryNode, loc, vec, stackPtr, ptrInfo, baseVecAlignment);
		// Freeze the index so we don't poison the clamping code we're about to emit.
		idx = mDAG.GetFreeze(idx);
		let partTy = partVT.GetType(mDAG.mContext);
		let partAlignment = mDAG.mDataLayout.PreferredAlign(partTy);
		// Then store the inserted part.
		if (partVT.IsVector)
		{
			let subStackPtr = mTLI.GetVectorSubVecPointer(mDAG, stackPtr, vecVT, partVT, idx);
			// Store the subvector.
			ch = mDAG.GetStore(ch, loc, part, subStackPtr, MachinePointerInfo.UnknownStack(mDAG.mMF), partAlignment);
		}
		else
		{
			let subStackPtr = mTLI.GetVectorElementPointer(mDAG, stackPtr, vecVT, idx);
			// Store the scalar value.
			ch = mDAG.GetTruncStore(ch, loc, part, subStackPtr, MachinePointerInfo.UnknownStack(mDAG.mMF), vecVT.Scalar, partAlignment);
		}
		// Finally, load the updated vector.
		return mDAG.GetLoad(op.Type, loc, ch, stackPtr, ptrInfo, baseVecAlignment);
	}

	SDValue ExpandConcatVectors(SDNode node)
	{
		SDLoc loc = node;
		let ops = scope List<SDValue>();
		let numOperands = node.NumOperands;
		let vectorIdxType = mTLI.GetVectorIdxTy(mDAG.mDataLayout);
		let vectorValueType = node[0].Type;
		let numSubElem = vectorValueType.Count;
		let elementValueType = mTLI.GetTypeToTransformTo(vectorValueType.Scalar);
		for (int i = 0; i < numOperands; i++)
		{
			let subOp = node[i];
			for (int idx = 0; idx < numSubElem; idx++)
				ops.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, elementValueType, subOp, mDAG.GetConstant((uint64)idx, loc, vectorIdxType)));
		}
		return mDAG.GetBuildVector(node.GetType(0), loc, ops);
	}

	SDValue ExpandVectorBuildThroughStack(SDNode node)
	{
		// We can't handle this case efficiently.  Allocate a sufficiently
		// aligned object on the stack, store each operand into it, then load
		// the result as a vector.
		// Create the stack frame object.
		let type = node.GetType(0);
		let memVT = (node is BuildVectorSDNode) ? type.Scalar : node[0].Type;
		SDLoc loc = node;
		let fiPtr = mDAG.CreateStackTemporary(type);
		let fi = ((FrameIndexSDNode)fiPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, fi);
		// Emit a store of each element to the stack slot.
		let stores = scope List<SDValue>();
		int typeByteSize = memVT.Bits / 8;
		// If the destination vector element type of a BUILD_VECTOR is narrower than
		// the source element type, only store the bits necessary.
		let truncate = (node is BuildVectorSDNode) && memVT.BitsLT(node[0].Type);
		// Store (in the right endianness) the elements to memory.
		let e = node.NumOperands;
		for (int i = 0; i != e; i++)
		{
			// Ignore undef elements.
			if (node[i].IsUndef)
				continue;
			int offset = typeByteSize * i;
			let idx = mDAG.GetMemBasePlusOffset(fiPtr, (uint64)offset, loc);
			if (truncate)
				stores.Add(mDAG.GetTruncStore(mDAG.EntryNode, loc, node[i], idx, ptrInfo.WithOffset(offset), memVT));
			else
				stores.Add(mDAG.GetStore(mDAG.EntryNode, loc, node[i], idx, ptrInfo.WithOffset(offset)));
		}
		SDValue storeChain = default;
		if (!stores.IsEmpty)
			storeChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, stores);
		else
			storeChain = mDAG.EntryNode;
		// Result is a load from the stack slot.
		return mDAG.GetLoad(type, loc, storeChain, fiPtr, ptrInfo);
	}

	/// Bitcast a floating-point value to an integer value. Only bitcast the part
	/// containing the sign bit if the target has no integer value capable of
	/// holding all bits of the floating-point value.
	void GetSignAsIntValue(ref FloatSignAsInt state, SDLoc loc, SDValue value)
	{
		let floatVT = value.Type;
		int numBits = floatVT.ScalarBits;
		state.mFloatVT = floatVT;
		let ivt = EVT.Integer(numBits);
		// Convert to an integer of the same size.
		if (mTLI.IsTypeLegal(ivt))
		{
			state.mIntValue = mDAG.GetNode(ISD.BITCAST, loc, ivt, value);
			state.mSignMask = APInt.SignedMin(numBits);
			state.mSignBit = (uint8)(numBits - 1);
			return;
		}
		let dataLayout = mDAG.mDataLayout;
		// Store the float to memory, then load the sign part out as an integer.
		let loadTy = mTLI.GetRegisterType(MVT.i8);
		// First create a temporary that is aligned for both the load and store.
		let stackPtr = mDAG.CreateStackTemporary(floatVT, loadTy);
		let fi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		// Then store the float to it.
		state.mFloatPtr = stackPtr;
		let mf = mDAG.mMF;
		state.mFloatPointerInfo = MachinePointerInfo.FixedStack(mf, fi);
		state.mChain = mDAG.GetStore(mDAG.EntryNode, loc, value, state.mFloatPtr, state.mFloatPointerInfo);
		SDValue intPtr = default;
		if (dataLayout.mBigEndian)
		{
			// Load out a legal integer with the same sign bit as the float.
			intPtr = stackPtr;
			state.mIntPointerInfo = state.mFloatPointerInfo;
		}
		else
		{
			// Advance the pointer so that the loaded byte will contain the sign bit.
			int byteOffset = (numBits / 8) - 1;
			intPtr = mDAG.GetMemBasePlusOffset(stackPtr, (uint64)byteOffset, loc);
			state.mIntPointerInfo = MachinePointerInfo.FixedStack(mf, fi, byteOffset);
		}
		state.mIntPtr = intPtr;
		state.mIntValue = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, loadTy, state.mChain, intPtr, state.mIntPointerInfo, MVT.i8);
		state.mSignMask = APInt.OneBit(loadTy.ScalarBits, 7);
		state.mSignBit = 7;
	}

	/// Replace the integer value produced by getSignAsIntValue() with a new value
	/// and cast the result back to a floating-point type.
	SDValue ModifySignAsInt(FloatSignAsInt state, SDLoc loc, SDValue newIntValue)
	{
		if (!state.mChain.IsValid)
			return mDAG.GetNode(ISD.BITCAST, loc, state.mFloatVT, newIntValue);
		// Override the part containing the sign bit in the value stored on the stack.
		let chain = mDAG.GetTruncStore(state.mChain, loc, newIntValue, state.mIntPtr, state.mIntPointerInfo, MVT.i8);
		return mDAG.GetLoad(state.mFloatVT, loc, chain, state.mFloatPtr, state.mFloatPointerInfo);
	}

	SDValue ExpandFCOPYSIGN(SDNode node)
	{
		SDLoc loc = node;
		let mag = node[0];
		let sign = node[1];
		// Get sign bit into an integer value.
		FloatSignAsInt signAsInt = default;
		GetSignAsIntValue(ref signAsInt, loc, sign);
		let intVT = signAsInt.mIntValue.Type;
		let signMask = mDAG.GetConstant(signAsInt.mSignMask, loc, intVT);
		var signBit = mDAG.GetNode(ISD.AND, loc, intVT, signAsInt.mIntValue, signMask);
		// If FABS is legal transform
		// FCOPYSIGN(x, y) => SignBit(y) ? -FABS(x) : FABS(x)
		let floatVT = mag.Type;
		if (mTLI.IsOperationLegalOrCustom(ISD.FABS, floatVT) && mTLI.IsOperationLegalOrCustom(ISD.FNEG, floatVT))
		{
			let absValue = mDAG.GetNode(ISD.FABS, loc, floatVT, mag);
			let negValue = mDAG.GetNode(ISD.FNEG, loc, floatVT, absValue);
			let cond = mDAG.GetSetCC(loc, GetSetCCResultType(intVT), signBit, mDAG.GetConstant(0, loc, intVT), CondCode.SETNE);
			return mDAG.GetSelect(loc, floatVT, cond, negValue, absValue);
		}
		// Transform Mag value to integer, and clear the sign bit.
		FloatSignAsInt magAsInt = default;
		GetSignAsIntValue(ref magAsInt, loc, mag);
		let magVT = magAsInt.mIntValue.Type;
		let clearSignMask = mDAG.GetConstant(~magAsInt.mSignMask, loc, magVT);
		let clearedSign = mDAG.GetNode(ISD.AND, loc, magVT, magAsInt.mIntValue, clearSignMask);
		// Get the signbit at the right position for MagAsInt.
		int shiftAmount = signAsInt.mSignBit - magAsInt.mSignBit;
		var shiftVT = intVT;
		if (signBit.ScalarBits < clearedSign.ScalarBits)
		{
			signBit = mDAG.GetNode(ISD.ZERO_EXTEND, loc, magVT, signBit);
			shiftVT = magVT;
		}
		if (shiftAmount > 0)
		{
			let shiftCnst = mDAG.GetConstant((uint64)shiftAmount, loc, shiftVT);
			signBit = mDAG.GetNode(ISD.SRL, loc, shiftVT, signBit, shiftCnst);
		}
		else if (shiftAmount < 0)
		{
			let shiftCnst = mDAG.GetConstant((uint64)-shiftAmount, loc, shiftVT);
			signBit = mDAG.GetNode(ISD.SHL, loc, shiftVT, signBit, shiftCnst);
		}
		if (signBit.ScalarBits > clearedSign.ScalarBits)
			signBit = mDAG.GetNode(ISD.TRUNCATE, loc, magVT, signBit);
		// Store the part with the modified sign and convert back to float.
		let copiedSign = mDAG.GetNode(ISD.OR, loc, magVT, clearedSign, signBit, SDNodeFlags.Disjoint);
		return ModifySignAsInt(magAsInt, loc, copiedSign);
	}

	SDValue ExpandFNEG(SDNode node)
	{
		// Get the sign bit as an integer.
		SDLoc loc = node;
		FloatSignAsInt signAsInt = default;
		GetSignAsIntValue(ref signAsInt, loc, node[0]);
		let intVT = signAsInt.mIntValue.Type;
		// Flip the sign.
		let signMask = mDAG.GetConstant(signAsInt.mSignMask, loc, intVT);
		let signFlip = mDAG.GetNode(ISD.XOR, loc, intVT, signAsInt.mIntValue, signMask);
		// Convert back to float.
		return ModifySignAsInt(signAsInt, loc, signFlip);
	}

	SDValue ExpandFABS(SDNode node)
	{
		SDLoc loc = node;
		let value = node[0];
		// Transform FABS(x) => FCOPYSIGN(x, 0.0) if FCOPYSIGN is legal.
		let floatVT = value.Type;
		if (mTLI.IsOperationLegalOrCustom(ISD.FCOPYSIGN, floatVT))
		{
			let zero = mDAG.GetConstantFP(0.0, loc, floatVT);
			return mDAG.GetNode(ISD.FCOPYSIGN, loc, floatVT, value, zero);
		}
		// Transform value to integer, clear the sign bit and transform back.
		FloatSignAsInt valueAsInt = default;
		GetSignAsIntValue(ref valueAsInt, loc, value);
		let intVT = valueAsInt.mIntValue.Type;
		let clearSignMask = mDAG.GetConstant(~valueAsInt.mSignMask, loc, intVT);
		let clearedSign = mDAG.GetNode(ISD.AND, loc, intVT, valueAsInt.mIntValue, clearSignMask);
		return ModifySignAsInt(valueAsInt, loc, clearedSign);
	}

	void ExpandDYNAMICSTACKALLOC(SDNode node, List<SDValue> results)
	{
		let spReg = mTLI.GetStackPointerRegisterToSaveRestore();
		SDLoc loc = node;
		let type = node.GetType(0);
		var tmp1 = SDValue(node, 0);
		var tmp2 = SDValue(node, 1);
		var tmp3 = node[2];
		var chain = tmp1[0];
		// Chain the dynamic stack allocation so that it doesn't modify the stack
		// pointer when other instructions are using the stack.
		chain = mDAG.GetCallSeqStart(chain, 0, 0, loc);
		let size = tmp2[1];
		let sp = mDAG.GetCopyFromReg(chain, loc, spReg, type);
		chain = sp.GetValue(1);
		let alignment = Math.Max(1, (int64)tmp3.mNode.AsZExtValue);
		// The stack grows down on all targets that are supported.
		int32 opc = ISD.SUB;
		let stackAlign = (int64)mDAG.mMF.mFrame.mStackAlign;
		tmp1 = mDAG.GetNode(opc, loc, type, sp, size);
		// Value
		if (alignment > stackAlign)
			tmp1 = mDAG.GetNode(ISD.AND, loc, type, tmp1, mDAG.GetSignedConstant(-alignment, loc, type));
		chain = mDAG.GetCopyToReg(chain, loc, spReg, tmp1);
		// Output chain
		tmp2 = mDAG.GetCallSeqEnd(chain, (uint64)0, (uint64)0, SDValue(), loc);
		results.Add(tmp1);
		results.Add(tmp2);
	}

	/// Emit a store/load combination to the stack.  This stores
	/// SrcOp to a stack slot of type SlotVT, truncating it if needed.  It then does
	/// a load from the stack slot to DestVT, extending it if needed.
	/// The resultant code need not be legal.
	SDValue EmitStackConvert(SDValue srcOp, EVT slotVT, EVT destVT, SDLoc loc) => EmitStackConvert(srcOp, slotVT, destVT, loc, mDAG.EntryNode);

	SDValue EmitStackConvert(SDValue srcOp, EVT slotVT, EVT destVT, SDLoc loc, SDValue chain)
	{
		let srcVT = srcOp.Type;
		let destType = destVT.GetType(mDAG.mContext);
		let destAlign = mDAG.mDataLayout.PreferredAlign(destType);
		// Don't convert with stack if the load/store is expensive.
		if ((srcVT.BitsGT(slotVT) && !mTLI.IsTruncStoreLegalOrCustom(srcOp.Type, slotVT)) || (slotVT.BitsLT(destVT) &&
			!mTLI.IsLoadExtLegalOrCustom(LoadExtType.ExtLoad, destVT, slotVT)))
			return default;
		// Create the stack frame object.
		let srcAlign = mDAG.mDataLayout.PreferredAlign(srcOp.Type.GetType(mDAG.mContext));
		var fiPtr = mDAG.CreateStackTemporary(slotVT.StoreSize, srcAlign);
		let stackPtrFI = (FrameIndexSDNode)fiPtr.mNode;
		let spfi = stackPtrFI.mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, spfi);
		// Emit a store to the stack slot.  Use a truncstore if the input value is
		// later than DestVT.
		SDValue store = default;
		if (srcVT.BitsGT(slotVT))
			store = mDAG.GetTruncStore(chain, loc, srcOp, fiPtr, ptrInfo, slotVT, srcAlign);
		else
			store = mDAG.GetStore(chain, loc, srcOp, fiPtr, ptrInfo, srcAlign);
		// Result is a load from the stack slot.
		if (slotVT.BitsEQ(destVT))
			return mDAG.GetLoad(destVT, loc, store, fiPtr, ptrInfo, destAlign);
		return mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, destVT, store, fiPtr, ptrInfo, slotVT, destAlign);
	}

	SDValue ExpandSCALARTOVECTOR(SDNode node)
	{
		SDLoc loc = node;
		// Create a vector sized/aligned stack slot, store the value to element #0,
		// then load the whole vector back out.
		var stackPtr = mDAG.CreateStackTemporary(node.GetType(0));
		let stackPtrFI = (FrameIndexSDNode)stackPtr.mNode;
		let spfi = stackPtrFI.mIndex;
		let ch = mDAG.GetTruncStore(mDAG.EntryNode, loc, node[0], stackPtr, MachinePointerInfo.FixedStack(mDAG.mMF, spfi), node.GetType(0).Scalar);
		return mDAG.GetLoad(node.GetType(0), loc, ch, stackPtr, MachinePointerInfo.FixedStack(mDAG.mMF, spfi));
	}

	static bool ExpandBVWithShuffles(SDNode node, SelectionDAG dag, TargetLowering tli, ref SDValue res)
	{
		let numElems = node.NumOperands;
		SDLoc loc = node;
		let type = node.GetType(0);
		// Try to group the scalars into pairs, shuffle the pairs together, then
		// shuffle the pairs of pairs together, etc. until the vector has
		// been built. This will work only if all of the necessary shuffle masks
		// are legal.
		// We do this in two phases; first to check the legality of the shuffles,
		// and next, assuming that all shuffles are legal, to create the new nodes.
		for (int phase = 0; phase < 2; phase++)
		{
			var intermedVals = scope List<(SDValue, List<int32>)>();
			var newIntermedVals = scope List<(SDValue, List<int32>)>();
			let indexLists = scope List<List<int32>>();
			defer { ClearAndDeleteItems!(indexLists); }
			for (int i = 0; i < numElems; i++)
			{
				let v = node[i];
				if (v.IsUndef)
					continue;
				SDValue vec = default;
				if (phase != 0)
					vec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, v);
				let indices = new List<int32>();
				indices.Add((int32)i);
				indexLists.Add(indices);
				intermedVals.Add((vec, indices));
			}
			while (intermedVals.Count > 2)
			{
				newIntermedVals.Clear();
				int e = intermedVals.Count & ~1;
				for (int i = 0; i < e; i += 2)
				{
					// This vector and the next vector are shuffled together (simply to
					// append the one to the other).
					let shuffleVec = scope List<int32>()..Resize(numElems, -1);
					let finalIndices = new List<int32>();
					indexLists.Add(finalIndices);
					finalIndices.Reserve((intermedVals[i].1.Count + intermedVals[i + 1].1.Count));
					int k = 0;
					for (int j = 0; j != intermedVals[i].1.Count; j++, k++)
					{
						shuffleVec[k] = (int32)j;
						finalIndices.Add(intermedVals[i].1[j]);
					}
					for (int j = 0; j != intermedVals[i + 1].1.Count; j++, k++)
					{
						shuffleVec[k] = (int32)(numElems + j);
						finalIndices.Add(intermedVals[i + 1].1[j]);
					}
					SDValue shuffle = default;
					if (phase != 0)
						shuffle = dag.GetVectorShuffle(type, loc, intermedVals[i].0, intermedVals[i + 1].0, shuffleVec);
					else if (!tli.IsShuffleMaskLegal(shuffleVec, type))
						return false;
					newIntermedVals.Add((shuffle, finalIndices));
				}
				// If we had an odd number of defined values, then append the last
				// element to the array of new vectors.
				if ((intermedVals.Count & 1) != 0)
					newIntermedVals.Add(intermedVals.Back);
				Swap!(intermedVals, newIntermedVals);
			}
			let vec1 = intermedVals[0].0;
			SDValue vec2 = default;
			if (intermedVals.Count > 1)
				vec2 = intermedVals[1].0;
			else if (phase != 0)
				vec2 = dag.GetUndef(type);
			let shuffleVec = scope List<int32>()..Resize(numElems, -1);
			for (int i < intermedVals[0].1.Count)
				shuffleVec[intermedVals[0].1[i]] = (int32)i;
			for (int i < intermedVals[1].1.Count)
				shuffleVec[intermedVals[1].1[i]] = (int32)(numElems + i);
			if (phase != 0)
				res = dag.GetVectorShuffle(type, loc, vec1, vec2, shuffleVec);
			else if (!tli.IsShuffleMaskLegal(shuffleVec, type))
				return false;
		}
		return true;
	}

	/// Expand a BUILD_VECTOR node on targets that don't
	/// support the operation, but do support the resultant vector type.
	SDValue ExpandBUILDVECTOR(SDNode node)
	{
		let numElems = node.NumOperands;
		SDValue value1 = default;
		SDValue value2 = default;
		SDLoc loc = node;
		let type = node.GetType(0);
		let opVT = node[0].Type;
		let eltVT = type.Scalar;
		// If the only non-undef value is the low element, turn this into a
		// SCALAR_TO_VECTOR node.  If this is { X, X, X, X }, determine X.
		var isOnlyLowElement = true;
		var moreThanTwoValues = false;
		var isConstant = true;
		for (int i = 0; i < numElems; i++)
		{
			let v = node[i];
			if (v.IsUndef)
				continue;
			if (i > 0)
				isOnlyLowElement = false;
			if (!(v.mNode is ConstantFPSDNode) && !(v.mNode is ConstantSDNode))
				isConstant = false;
			if (value1.mNode == null)
				value1 = v;
			else if (value2.mNode == null)
			{
				if (v != value1)
					value2 = v;
			}
			else if ((v != value1) && (v != value2))
				moreThanTwoValues = true;
		}
		if (value1.mNode == null)
			return mDAG.GetUndef(type);
		if (isOnlyLowElement)
			return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, node[0]);
		// If all elements are constants, create a load from the constant pool.
		if (isConstant)
		{
			let cv = scope List<Constant>();
			let e = numElems;
			for (int i = 0; i != e; i++)
			{
				if (let v = node[i].mNode as ConstantFPSDNode)
					cv.Add(v.mValue);
				else if (let v = node[i].mNode as ConstantSDNode)
				{
					if (opVT == eltVT)
						cv.Add(v.mValue);
					else
					{
						// If OpVT and EltVT don't match, EltVT is not legal and the
						// element values have been promoted/truncated earlier.  Undo this;
						// we don't want a v16i8 to become a v16i32 for example.
						let ci = v.mValue;
						cv.Add(mDAG.mContext.GetInt(eltVT.GetType(mDAG.mContext), ci.mValue.ZExtOrTrunc(eltVT.Bits)));
					}
				}
				else
				{
					let opNTy = eltVT.GetType(mDAG.mContext);
					cv.Add(UndefValue.Get(opNTy));
				}
			}
			let cp = mDAG.mContext.GetAggregate(type.GetType(mDAG.mContext), cv);
			var cpIdx = mDAG.GetConstantPool(cp, mTLI.GetPointerTy(mDAG.mDataLayout));
			let alignment = ((ConstantPoolSDNode)cpIdx.mNode).mAlign;
			return mDAG.GetLoad(type, loc, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), alignment);
		}
		let definedValues = scope HashSet<SDValue>();
		for (int i = 0; i < numElems; i++)
		{
			if (node[i].IsUndef)
				continue;
			definedValues.Add(node[i]);
		}
		if (mTLI.ShouldExpandBuildVectorWithShuffles(type, definedValues.Count))
		{
			if (!moreThanTwoValues)
			{
				let shuffleVec = scope List<int32>()..Resize(numElems, -1);
				for (int i = 0; i < numElems; i++)
				{
					let v = node[i];
					if (v.IsUndef)
						continue;
					shuffleVec[i] = (v == value1) ? 0 : (int32)numElems;
				}
				if (mTLI.IsShuffleMaskLegal(shuffleVec, node.GetType(0)))
				{
					// Get the splatted value into the low element of a vector register.
					let vec1 = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, value1);
					SDValue vec2 = default;
					if (value2.mNode != null)
						vec2 = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, value2);
					else
						vec2 = mDAG.GetUndef(type);
					// Return shuffle(LowValVec, undef, <0,0,0,0>)
					return mDAG.GetVectorShuffle(type, loc, vec1, vec2, shuffleVec);
				}
			}
			else
			{
				SDValue res = default;
				if (ExpandBVWithShuffles(node, mDAG, mTLI, ref res))
					return res;
			}
		}
		// Otherwise, we can't handle this case efficiently.
		return ExpandVectorBuildThroughStack(node);
	}

	SDValue ExpandSPLATVECTOR(SDNode node)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let splatVal = node[0];
		return mDAG.GetSplatBuildVector(type, loc, splatVal);
	}

	/// Expand a node into a call to a libcall, returning the value as the first
	/// result and the chain as the second.  If the result value does not fit into a
	/// register, return the lo part and set the hi part to the by-reg argument in
	/// the first.  If it does fit into a single register, return the result and
	/// leave the Hi part unset.
	(SDValue, SDValue) ExpandLibCall(RTLIB lc, SDNode node, List<ArgListEntry> args, bool isSigned, EVT retVT)
	{
		if (!mTLI.HasLibcall(lc))
			NoLibcall(node);
		let retTy = retVT.GetType(mDAG.mContext);
		// By default, the input chain to this libcall is the entry node of the
		// function. If the libcall is going to be emitted as a tail call then
		// TLI.isUsedByReturnOnly will change it to the right chain if the return
		// node which is being folded has a non-entry input chain.
		var inChain = mDAG.EntryNode;
		// isTailCall may be true since the callee does not reference caller stack
		// frame. Check if it's in the right position and that the return types match.
		var tcChain = inChain;
		let f = mDAG.mMF.mSource;
		let isTailCall = mTLI.IsInTailCallPosition(mDAG, node, ref tcChain) && ((retTy == f.ReturnType) || f.ReturnType.IsVoid);
		if (isTailCall)
			inChain = tcChain;
		let cli = scope CallLoweringInfo(mDAG);
		let signExtend = mTLI.ShouldSignExtendTypeInLibCall(retTy, isSigned);
		cli.mLoc = node;
		cli.mChain = inChain;
		cli.mArgs.AddRange(args);
		cli.SetLibCallee(lc, retTy);
		cli.mIsTailCall = isTailCall;
		cli.mRetSExt = signExtend;
		cli.mRetZExt = !signExtend;
		cli.mIsPostTypeLegalization = true;
		let callInfo = mTLI.LowerCallTo(cli);
		if (callInfo.chain.mNode == null)
		{
			// It's a tailcall, return the chain (which is the DAG root).
			return (mDAG.Root, mDAG.Root);
		}
		return callInfo;
	}

	(SDValue, SDValue) ExpandLibCall(RTLIB lc, SDNode node, bool isSigned)
	{
		let args = scope List<ArgListEntry>();
		for (let op in node.Operands)
		{
			let argVT = op.Type;
			let argTy = argVT.GetType(mDAG.mContext);
			var entry = ArgListEntry(op, argTy);
			entry.mIsSExt = mTLI.ShouldSignExtendTypeInLibCall(argTy, isSigned);
			entry.mIsZExt = !entry.mIsSExt;
			args.Add(entry);
		}
		return ExpandLibCall(lc, node, args, isSigned, node.GetType(0));
	}

	void ExpandFPLibCall(SDNode node, RTLIB lc, List<SDValue> results)
	{
		if (lc == RTLIB.UNKNOWN_LIBCALL)
			Runtime.FatalError("Can't create an unknown libcall!");
		if (node.IsStrictFPOpcode)
		{
			let retVT = node.GetType(0);
			let ops = scope List<SDValue>(node.Operands.Skip(1));
			MakeLibCallOptions callOptions = default;
			callOptions.mIsPostTypeLegalization = true;
			// FIXME: This doesn't support tail calls.
			let tmp = mTLI.MakeLibCall(mDAG, lc, retVT, ops, callOptions, node, node[0]);
			results.Add(tmp.result);
			results.Add(tmp.chain);
		}
		else
		{
			let isSignedArgument = node.mOpcode == ISD.FLDEXP;
			let tmp = ExpandLibCall(lc, node, isSignedArgument).0;
			results.Add(tmp);
		}
	}

	/// Expand the node to a libcall based on the result type.
	void ExpandFPLibCall(SDNode node, RTLIB callF32, RTLIB callF64, RTLIB callF80, RTLIB callF128, RTLIB callPPCF128, List<SDValue> results)
	{
		let lc = DAGTypeLegalizer.GetFPLibCall(node.GetSimpleType(0), callF32, callF64, callF80, callF128, callPPCF128);
		ExpandFPLibCall(node, lc, results);
	}

	void ExpandFastFPLibCall(SDNode node, bool isFast, (RTLIB, RTLIB) callF32, (RTLIB, RTLIB) callF64, (RTLIB, RTLIB) callF80,
		(RTLIB, RTLIB) callF128, (RTLIB, RTLIB) callPPCF128, List<SDValue> results)
	{
		let type = node.GetSimpleType(0);
		RTLIB lc = .UNKNOWN_LIBCALL;
		// FIXME: Probably should define fast to respect nan/inf and only be
		// approximate functions.
		if (isFast)
			lc = DAGTypeLegalizer.GetFPLibCall(type, callF32.0, callF64.0, callF80.0, callF128.0, callPPCF128.0);
		if (!isFast || (!mTLI.HasLibcall(lc)))
		{
			// Fall back if we don't have a fast implementation.
			lc = DAGTypeLegalizer.GetFPLibCall(type, callF32.1, callF64.1, callF80.1, callF128.1, callPPCF128.1);
		}
		ExpandFPLibCall(node, lc, results);
	}

	SDValue ExpandIntLibCall(SDNode node, bool isSigned, RTLIB callI8, RTLIB callI16, RTLIB callI32, RTLIB callI64, RTLIB callI128)
	{
		RTLIB lc = .UNKNOWN_LIBCALL;
		switch (node.GetSimpleType(0))
		{
		case MVT.i8:
			lc = callI8;
		case MVT.i16:
			lc = callI16;
		case MVT.i32:
			lc = callI32;
		case MVT.i64:
			lc = callI64;
		case MVT.i128:
			lc = callI128;
		default:
			Runtime.FatalError("Unexpected request for libcall!");
		}
		return ExpandLibCall(lc, node, isSigned).0;
	}

	/// Expand the node to a libcall based on first argument type (for instance
	/// lround and its variant).
	void ExpandArgFPLibCall(SDNode node, RTLIB callF32, RTLIB callF64, RTLIB callF80, RTLIB callF128, RTLIB callPPCF128, List<SDValue> results)
	{
		let inVT = (node[node.IsStrictFPOpcode ? 1 : 0]).Type;
		let lc = DAGTypeLegalizer.GetFPLibCall(inVT.Simple, callF32, callF64, callF80, callF128, callPPCF128);
		ExpandFPLibCall(node, lc, results);
	}

	SDValue ExpandBitCountingLibCall(SDNode node, RTLIB callI32, RTLIB callI64, RTLIB callI128)
	{
		RTLIB lc = .UNKNOWN_LIBCALL;
		switch (node.GetSimpleType(0))
		{
		case MVT.i32:
			lc = callI32;
		case MVT.i64:
			lc = callI64;
		case MVT.i128:
			lc = callI128;
		default:
			Runtime.FatalError("Unexpected request for libcall!");
		}
		// Bit-counting libcalls have one unsigned argument and return `int`.
		// Note that `int` may be illegal on this target; ExpandLibCall will
		// take care of promoting it to a legal type.
		let op = node[0];
		let intVT = EVT.Integer(mDAG.mLibInfo.IntSize);
		let argVT = op.Type;
		let argTy = argVT.GetType(mDAG.mContext);
		var arg = ArgListEntry(op, argTy);
		arg.mIsSExt = mTLI.ShouldSignExtendTypeInLibCall(argTy, false);
		arg.mIsZExt = !arg.mIsSExt;
		var res = ExpandLibCall(lc, node, scope List<ArgListEntry>(ArgListEntry[?](arg)), true, intVT).0;
		// If ExpandLibCall created a tail call, the result was already
		// of the correct type. Otherwise, we need to sign extend it.
		if (res.Type != MVT.Other)
			res = mDAG.GetSExtOrTrunc(res, node, node.GetType(0));
		return res;
	}

	/// Issue libcalls to __{u}divmod to compute div / rem pairs.
	void ExpandDivRemLibCall(SDNode node, List<SDValue> results)
	{
		int32 opcode = node.mOpcode;
		let isSigned = opcode == ISD.SDIVREM;
		RTLIB lc = .UNKNOWN_LIBCALL;
		switch (node.GetSimpleType(0))
		{
		case MVT.i8:
			lc = isSigned ? RTLIB.SDIVREM_I8 : RTLIB.UDIVREM_I8;
		case MVT.i16:
			lc = isSigned ? RTLIB.SDIVREM_I16 : RTLIB.UDIVREM_I16;
		case MVT.i32:
			lc = isSigned ? RTLIB.SDIVREM_I32 : RTLIB.UDIVREM_I32;
		case MVT.i64:
			lc = isSigned ? RTLIB.SDIVREM_I64 : RTLIB.UDIVREM_I64;
		case MVT.i128:
			lc = isSigned ? RTLIB.SDIVREM_I128 : RTLIB.UDIVREM_I128;
		default:
			Runtime.FatalError("Unexpected request for libcall!");
		}
		// The input chain to this libcall is the entry node of the function.
		// Legalizing the call will automatically add the previous call to the
		// dependence.
		let inChain = mDAG.EntryNode;
		let retVT = node.GetType(0);
		let retTy = retVT.GetType(mDAG.mContext);
		let args = scope List<ArgListEntry>();
		for (let op in node.Operands)
		{
			let argVT = op.Type;
			let argTy = argVT.GetType(mDAG.mContext);
			var entry = ArgListEntry(op, argTy);
			entry.mIsSExt = isSigned;
			entry.mIsZExt = !isSigned;
			args.Add(entry);
		}
		// Also pass the return address of the remainder.
		var fiPtr = mDAG.CreateStackTemporary(retVT);
		var entry = ArgListEntry(fiPtr, mDAG.mContext.GetPointer());
		entry.mIsSExt = isSigned;
		entry.mIsZExt = !isSigned;
		args.Add(entry);
		if (!mTLI.HasLibcall(lc))
			NoLibcall(node);
		SDLoc loc = node;
		let cli = scope CallLoweringInfo(mDAG);
		cli.mLoc = loc;
		cli.mChain = inChain;
		cli.mArgs.AddRange(args);
		cli.SetLibCallee(lc, retTy);
		cli.mRetSExt = isSigned;
		cli.mRetZExt = !isSigned;
		let callInfo = mTLI.LowerCallTo(cli);
		// Remainder is loaded back from the stack frame.
		let fi = ((FrameIndexSDNode)fiPtr.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, fi);
		let rem = mDAG.GetLoad(retVT, loc, callInfo.chain, fiPtr, ptrInfo);
		results.Add(callInfo.result);
		results.Add(rem);
	}

	/// Whether there is a sincos function. __sincos_stret of Darwin is not supported.
	static bool IsSinCosLibcallAvailable(SDNode node, TargetLowering tli) => tli.HasLibcall(RTLIB.GetFP("SINCOS", node.GetType(0)));

	/// Only issue sincos libcall if both sin and cos are needed.
	static bool UseSinCos(SDNode node)
	{
		int32 otherOpcode = (node.mOpcode == ISD.FSIN) ? ISD.FCOS : ISD.FSIN;
		let op0 = node[0];
		for (let user in op0.mNode.Users)
		{
			if (user == node)
				continue;
			// The other user might have been turned into sincos already.
			if ((user.mOpcode == otherOpcode) || (user.mOpcode == ISD.FSINCOS))
				return true;
		}
		return false;
	}

	SDValue ExpandLdexp(SDNode node)
	{
		SDLoc loc = node;
		let type = node.GetType(0);
		let x = node[0];
		let n = node[1];
		let expVT = n.Type;
		let asIntVT = type.ChangeTypeToInteger();
		if (asIntVT == EVT())
			return default;
		if (node.mOpcode == ISD.STRICT_FLDEXP)
			return default;
		SDNodeFlags nsw = default;
		nsw = nsw.With(.NoSignedWrap, true);
		SDNodeFlags nuwNsw = default;
		nuwNsw = nuwNsw.With(.NoUnsignedWrap, true);
		nuwNsw = nuwNsw.With(.NoSignedWrap, true);
		let setCCVT = mTLI.GetSetCCResultType(mDAG.mDataLayout, expVT);
		let fltSem = type.FloatKind;
		let maxExpVal = fltSem.MaxExponent;
		let minExpVal = fltSem.MinExponent;
		let precision = fltSem.Precision;
		let maxExp = mDAG.GetSignedConstant(maxExpVal, loc, expVT);
		let minExp = mDAG.GetSignedConstant(minExpVal, loc, expVT);
		let doubleMaxExp = mDAG.GetSignedConstant(2 * maxExpVal, loc, expVT);
		let scaleUpK = APFloat.PowerOfTwo(fltSem, maxExpVal);
		// Offset by precision to avoid denormal range.
		let scaleDownK = APFloat.PowerOfTwo(fltSem, minExpVal + precision);
		// TODO: Should really introduce control flow and use a block for the >
		// MaxExp, < MinExp cases
		// First, handle exponents Exp > MaxExp and scale down.
		let nGtMaxExp = mDAG.GetSetCC(loc, setCCVT, n, maxExp, CondCode.SETGT);
		let decN0 = mDAG.GetNode(ISD.SUB, loc, expVT, n, maxExp, nsw);
		let clampMaxVal = mDAG.GetConstant((uint64)(maxExpVal * 3), loc, expVT);
		let clampNBig = mDAG.GetNode(ISD.SMIN, loc, expVT, n, clampMaxVal);
		let decN1 = mDAG.GetNode(ISD.SUB, loc, expVT, clampNBig, doubleMaxExp, nsw);
		let scaleUpTwice = mDAG.GetSetCC(loc, setCCVT, n, doubleMaxExp, CondCode.SETUGT);
		let scaleUpVal = mDAG.GetConstantFP(scaleUpK, loc, type);
		let scaleUp0 = mDAG.GetNode(ISD.FMUL, loc, type, x, scaleUpVal);
		let scaleUp1 = mDAG.GetNode(ISD.FMUL, loc, type, scaleUp0, scaleUpVal);
		let selectNBig = mDAG.GetNode(ISD.SELECT, loc, expVT, scaleUpTwice, decN1, decN0);
		let selectXBig = mDAG.GetNode(ISD.SELECT, loc, type, scaleUpTwice, scaleUp1, scaleUp0);
		// Now handle exponents Exp < MinExp
		let nLtMinExp = mDAG.GetSetCC(loc, setCCVT, n, minExp, CondCode.SETLT);
		let increment0 = mDAG.GetConstant((uint64)-(minExpVal + precision), loc, expVT);
		let increment1 = mDAG.GetConstant((uint64)(-2 * (minExpVal + precision)), loc, expVT);
		let incN0 = mDAG.GetNode(ISD.ADD, loc, expVT, n, increment0, nuwNsw);
		let clampMinVal = mDAG.GetSignedConstant((3 * minExpVal) + (2 * precision), loc, expVT);
		let clampNSmall = mDAG.GetNode(ISD.SMAX, loc, expVT, n, clampMinVal);
		let incN1 = mDAG.GetNode(ISD.ADD, loc, expVT, clampNSmall, increment1, nsw);
		let scaleDownVal = mDAG.GetConstantFP(scaleDownK, loc, type);
		let scaleDown0 = mDAG.GetNode(ISD.FMUL, loc, type, x, scaleDownVal);
		let scaleDown1 = mDAG.GetNode(ISD.FMUL, loc, type, scaleDown0, scaleDownVal);
		let scaleDownTwice = mDAG.GetSetCC(loc, setCCVT, n, mDAG.GetSignedConstant((2 * minExpVal) + precision, loc, expVT), CondCode.SETULT);
		let selectNSmall = mDAG.GetNode(ISD.SELECT, loc, expVT, scaleDownTwice, incN1, incN0);
		let selectXSmall = mDAG.GetNode(ISD.SELECT, loc, type, scaleDownTwice, scaleDown1, scaleDown0);
		// Now combine the two out of range exponent handling cases with the base
		// case.
		let newX = mDAG.GetNode(ISD.SELECT, loc, type, nGtMaxExp, selectXBig, mDAG.GetNode(ISD.SELECT, loc, type, nLtMinExp, selectXSmall, x));
		let newN = mDAG.GetNode(ISD.SELECT, loc, expVT, nGtMaxExp, selectNBig, mDAG.GetNode(ISD.SELECT, loc, expVT, nLtMinExp, selectNSmall, n));
		let biasedN = mDAG.GetNode(ISD.ADD, loc, expVT, newN, maxExp, nsw);
		let exponentShiftAmt = mDAG.GetShiftAmountConstant((uint64)(precision - 1), expVT, loc);
		let castExpToValTy = mDAG.GetZExtOrTrunc(biasedN, loc, asIntVT);
		let asInt = mDAG.GetNode(ISD.SHL, loc, asIntVT, castExpToValTy, exponentShiftAmt, nuwNsw);
		let asFP = mDAG.GetNode(ISD.BITCAST, loc, type, asInt);
		return mDAG.GetNode(ISD.FMUL, loc, type, newX, asFP);
	}

	SDValue ExpandFrexp(SDNode node)
	{
		SDLoc loc = node;
		let val = node[0];
		let type = val.Type;
		let expVT = node.GetType(1);
		let asIntVT = type.ChangeTypeToInteger();
		if (asIntVT == EVT())
			return default;
		let fltSem = type.FloatKind;
		let minExpVal = fltSem.MinExponent;
		let precision = fltSem.Precision;
		int bitSize = type.ScalarBits;
		// TODO: Could introduce control flow and skip over the denormal handling.
		// scale_up = fmul value, scalbn(1.0, precision + 1)
		// extracted_exp = (bitcast value to uint) >> precision - 1
		// biased_exp = extracted_exp + min_exp
		// extracted_fract = (bitcast value to uint) & (fract_mask | sign_mask)
		// is_denormal = val < smallest_normalized
		// computed_fract = is_denormal ? scale_up : extracted_fract
		// computed_exp = is_denormal ? biased_exp + (-precision - 1) : biased_exp
		// result_0 =  (!isfinite(val) || iszero(val)) ? val : computed_fract
		// result_1 =  (!isfinite(val) || iszero(val)) ? 0 : computed_exp
		let negSmallestNormalizedInt = mDAG.GetConstant(APFloat.SmallestNormalized(fltSem, true).mBits, loc, asIntVT);
		let smallestNormalizedInt = mDAG.GetConstant(APFloat.SmallestNormalized(fltSem, false).mBits, loc, asIntVT);
		// Masks out the exponent bits.
		let expMask = mDAG.GetConstant(APFloat.Infinity(fltSem).mBits, loc, asIntVT);
		// Mask out the exponent part of the value.
		// e.g, for f32 FractSignMaskVal = 0x807fffff
		var fractSignMaskVal = APInt.BitsSet(bitSize, 0, precision - 1);
		fractSignMaskVal.SetBit(bitSize - 1);
		// Set the sign bit
		let signMaskVal = APInt.SignedMax(bitSize);
		let signMask = mDAG.GetConstant(signMaskVal, loc, asIntVT);
		let fractSignMask = mDAG.GetConstant(fractSignMaskVal, loc, asIntVT);
		// Scale a possible denormal input.
		// e.g., for f64, 0x1p+54
		let scaleUpKVal = APFloat.PowerOfTwo(fltSem, precision + 1);
		let scaleUpK = mDAG.GetConstantFP(scaleUpKVal, loc, type);
		let scaleUp = mDAG.GetNode(ISD.FMUL, loc, type, val, scaleUpK);
		let setCCVT = mTLI.GetSetCCResultType(mDAG.mDataLayout, type);
		let asInt = mDAG.GetNode(ISD.BITCAST, loc, asIntVT, val);
		let abs = mDAG.GetNode(ISD.AND, loc, asIntVT, asInt, signMask);
		let addNegSmallestNormal = mDAG.GetNode(ISD.ADD, loc, asIntVT, abs, negSmallestNormalizedInt);
		let denormOrZero = mDAG.GetSetCC(loc, setCCVT, addNegSmallestNormal, negSmallestNormalizedInt, CondCode.SETULE);
		let isDenormal = mDAG.GetSetCC(loc, setCCVT, abs, smallestNormalizedInt, CondCode.SETULT);
		let minExp = mDAG.GetSignedConstant(minExpVal, loc, expVT);
		let zero = mDAG.GetConstant(0, loc, expVT);
		let scaledAsInt = mDAG.GetNode(ISD.BITCAST, loc, asIntVT, scaleUp);
		let scaledSelect = mDAG.GetNode(ISD.SELECT, loc, asIntVT, isDenormal, scaledAsInt, asInt);
		let expMaskScaled = mDAG.GetNode(ISD.AND, loc, asIntVT, scaledAsInt, expMask);
		let scaledValue = mDAG.GetNode(ISD.SELECT, loc, asIntVT, isDenormal, expMaskScaled, abs);
		// Extract the exponent bits.
		let exponentShiftAmt = mDAG.GetShiftAmountConstant((uint64)(precision - 1), asIntVT, loc);
		let shiftedExp = mDAG.GetNode(ISD.SRL, loc, asIntVT, scaledValue, exponentShiftAmt);
		let exp = mDAG.GetSExtOrTrunc(shiftedExp, loc, expVT);
		let normalBiasedExp = mDAG.GetNode(ISD.ADD, loc, expVT, exp, minExp);
		let denormalOffset = mDAG.GetConstant((uint64)(-precision - 1), loc, expVT);
		let denormalExpBias = mDAG.GetNode(ISD.SELECT, loc, expVT, isDenormal, denormalOffset, zero);
		let maskedFractAsInt = mDAG.GetNode(ISD.AND, loc, asIntVT, scaledSelect, fractSignMask);
		let half = APFloat.PowerOfTwo(fltSem, -1);
		let fpHalf = mDAG.GetConstant(half.mBits, loc, asIntVT);
		let or = mDAG.GetNode(ISD.OR, loc, asIntVT, maskedFractAsInt, fpHalf);
		let maskedFract = mDAG.GetNode(ISD.BITCAST, loc, type, or);
		let computedExp = mDAG.GetNode(ISD.ADD, loc, expVT, normalBiasedExp, denormalExpBias);
		let result0 = mDAG.GetNode(ISD.SELECT, loc, type, denormOrZero, val, maskedFract);
		let result1 = mDAG.GetNode(ISD.SELECT, loc, expVT, denormOrZero, zero, computedExp);
		return mDAG.GetMergeValues(SDValue[?](result0, result1), loc);
	}

	/// This function is responsible for legalizing a
	/// INT_TO_FP operation of the specified operand when the target requests that
	/// we expand it.  At this point, we know that the result and operand types are
	/// legal for the target.
	SDValue ExpandLegalINTTOFP(SDNode node, ref SDValue chain)
	{
		let isSigned = (node.mOpcode == ISD.STRICT_SINT_TO_FP) || (node.mOpcode == ISD.SINT_TO_FP);
		let destVT = node.GetType(0);
		SDLoc loc = node;
		int opNo = node.IsStrictFPOpcode ? 1 : 0;
		let op0 = node[opNo];
		let srcVT = op0.Type;
		// TODO: Should any fast-math-flags be set for the created nodes?
		if ((srcVT == MVT.i32) && mTLI.IsTypeLegal(MVT.f64) && (destVT.BitsLE(MVT.f64) ||
			mTLI.IsOperationLegal(node.IsStrictFPOpcode ? ISD.STRICT_FP_EXTEND : ISD.FP_EXTEND, destVT)))
		{
			// Get the stack frame index of a 8 byte buffer.
			let stackSlot = mDAG.CreateStackTemporary(MVT.f64);
			var lo = op0;
			// if signed map to unsigned space
			if (isSigned)
			{
				// Invert sign bit (signed to unsigned mapping).
				lo = mDAG.GetNode(ISD.XOR, loc, MVT.i32, lo, mDAG.GetConstant(0x80000000, loc, MVT.i32));
			}
			// Initial hi portion of constructed double.
			var hi = mDAG.GetConstant(0x43300000, loc, MVT.i32);
			// If this a big endian target, swap the lo and high data.
			if (mDAG.mDataLayout.mBigEndian)
				Swap!(lo, hi);
			var memChain = mDAG.EntryNode;
			// Store the lo of the constructed double.
			let store1 = mDAG.GetStore(memChain, loc, lo, stackSlot, MachinePointerInfo());
			// Store the hi of the constructed double.
			let hiPtr = mDAG.GetMemBasePlusOffset(stackSlot, 4, loc);
			let store2 = mDAG.GetStore(memChain, loc, hi, hiPtr, MachinePointerInfo());
			memChain = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, store1, store2);
			// load the constructed double
			let load = mDAG.GetLoad(MVT.f64, loc, memChain, stackSlot, MachinePointerInfo());
			// FP constant to bias correct the final result
			let bias = mDAG.GetConstantFP(APFloat(.Double, .(64, isSigned ? 0x4330000080000000 : 0x4330000000000000)), loc, MVT.f64);
			// Subtract the bias and get the final result.
			SDValue sub = default;
			SDValue result = default;
			if (node.IsStrictFPOpcode)
			{
				sub = mDAG.GetNode(ISD.STRICT_FSUB, loc, mDAG.GetVTList(MVT.f64, MVT.Other), SDValue[?](node[0], load, bias));
				chain = sub.GetValue(1);
				if (destVT != sub.Type)
				{
					(SDValue, SDValue) resultPair = default;
					resultPair = mDAG.GetStrictFPExtendOrRound(sub, chain, loc, destVT);
					result = resultPair.0;
					chain = resultPair.1;
				}
				else
					result = sub;
			}
			else
			{
				sub = mDAG.GetNode(ISD.FSUB, loc, MVT.f64, load, bias);
				result = mDAG.GetFPExtendOrRound(sub, loc, destVT);
			}
			return result;
		}
		if (isSigned)
			return default;
		// TODO: Generalize this for use with other types.
		if ((((srcVT == MVT.i32) || (srcVT == MVT.i64)) && (destVT == MVT.f32)) || ((srcVT == MVT.i64) && (destVT == MVT.f64)))
		{
			// For unsigned conversions, convert them to signed conversions using the
			// algorithm from the x86_64 __floatundisf in compiler_rt. That method
			// should be valid for i32->f32 as well.
			// More generally this transform should be valid if there are 3 more bits
			// in the integer type than the significand. Rounding uses the first bit
			// after the width of the significand and the OR of all bits after that. So
			// we need to be able to OR the shifted out bit into one of the bits that
			// participate in the OR.
			// TODO: This really should be implemented using a branch rather than a
			// select.  We happen to get lucky and machinesink does the right
			// thing most of the time.  This would be a good candidate for a
			// pseudo-op, or, even better, for whole-function isel.
			let setCCVT = GetSetCCResultType(srcVT);
			let signBitTest = mDAG.GetSetCC(loc, setCCVT, op0, mDAG.GetConstant(0, loc, srcVT), CondCode.SETLT);
			let shiftConst = mDAG.GetShiftAmountConstant(1, srcVT, loc);
			let shr = mDAG.GetNode(ISD.SRL, loc, srcVT, op0, shiftConst);
			let andConst = mDAG.GetConstant(1, loc, srcVT);
			let and = mDAG.GetNode(ISD.AND, loc, srcVT, op0, andConst);
			let or = mDAG.GetNode(ISD.OR, loc, srcVT, and, shr);
			SDValue slow = default;
			SDValue fast = default;
			if (node.IsStrictFPOpcode)
			{
				// In strict mode, we must avoid spurious exceptions, and therefore
				// must make sure to only emit a single STRICT_SINT_TO_FP.
				let inCvt = mDAG.GetSelect(loc, srcVT, signBitTest, or, op0);
				// The STRICT_SINT_TO_FP inherits the exception mode from the
				// incoming STRICT_UINT_TO_FP node; the STRICT_FADD node can
				// never raise any exception.
				SDNodeFlags flags = default;
				flags = flags.With(.NoFPExcept, node.mFlags.Has(.NoFPExcept));
				fast = mDAG.GetNode(ISD.STRICT_SINT_TO_FP, loc, mDAG.GetVTList(destVT, MVT.Other), SDValue[?](node[0], inCvt), flags);
				flags = flags.With(.NoFPExcept, true);
				slow = mDAG.GetNode(ISD.STRICT_FADD, loc, mDAG.GetVTList(destVT, MVT.Other), SDValue[?](fast.GetValue(1), fast, fast), flags);
				chain = slow.GetValue(1);
			}
			else
			{
				let signCvt = mDAG.GetNode(ISD.SINT_TO_FP, loc, destVT, or);
				slow = mDAG.GetNode(ISD.FADD, loc, destVT, signCvt, signCvt);
				fast = mDAG.GetNode(ISD.SINT_TO_FP, loc, destVT, op0);
			}
			return mDAG.GetSelect(loc, destVT, signBitTest, slow, fast);
		}
		// Don't expand it if there isn't cheap fadd.
		if (!mTLI.IsOperationLegalOrCustom(node.IsStrictFPOpcode ? ISD.STRICT_FADD : ISD.FADD, destVT))
			return default;
		// The following optimization is valid only if every value in SrcVT (when
		// treated as signed) is representable in DestVT.  Check that the mantissa
		// size of DestVT is >= than the number of bits in SrcVT -1.
		SDValue tmp1 = default;
		if (node.IsStrictFPOpcode)
			tmp1 = mDAG.GetNode(ISD.STRICT_SINT_TO_FP, loc, mDAG.GetVTList(destVT, MVT.Other), SDValue[?](node[0], op0));
		else
			tmp1 = mDAG.GetNode(ISD.SINT_TO_FP, loc, destVT, op0);
		let signSet = mDAG.GetSetCC(loc, GetSetCCResultType(srcVT), op0, mDAG.GetConstant(0, loc, srcVT), CondCode.SETLT);
		let zero = mDAG.GetIntPtrConstant(0, loc);
		let four = mDAG.GetIntPtrConstant(4, loc);
		let cstOffset = mDAG.GetSelect(loc, zero.Type, signSet, four, zero);
		// If the sign bit of the integer is set, the large number will be treated
		// as a negative number.  To counteract this, the dynamic code adds an
		// offset depending on the data type.
		uint64 ff = 0;
		switch (srcVT.Simple)
		{
		case MVT.i8:
			ff = 0x43800000;
		// 2^8  (as a float)
		case MVT.i16:
			ff = 0x47800000;
		// 2^16 (as a float)
		case MVT.i32:
			ff = 0x4F800000;
		// 2^32 (as a float)
		case MVT.i64:
			ff = 0x5F800000;
		default:
			return default;
		// 2^64 (as a float)
		}
		if (!mDAG.mDataLayout.mBigEndian)
			ff <<= 32;
		let fudgeFactor = mDAG.mContext.GetInt(mDAG.mContext.Int64Type, ff);
		var cpIdx = mDAG.GetConstantPool(fudgeFactor, mTLI.GetPointerTy(mDAG.mDataLayout));
		var alignment = ((ConstantPoolSDNode)cpIdx.mNode).mAlign;
		cpIdx = mDAG.GetNode(ISD.ADD, loc, cpIdx.Type, cpIdx, cstOffset);
		alignment = MathExtras.CommonAlignment(alignment, 4);
		SDValue fudgeInReg = default;
		if (destVT == MVT.f32)
			fudgeInReg = mDAG.GetLoad(MVT.f32, loc, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), alignment);
		else
		{
			let load = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, destVT, mDAG.EntryNode, cpIdx, MachinePointerInfo.ConstantPool(mDAG.mMF), MVT.f32, alignment);
			let handle = scope HandleSDNode(load);
			LegalizeOp(load.mNode);
			fudgeInReg = handle.Value;
		}
		if (node.IsStrictFPOpcode)
		{
			let result = mDAG.GetNode(ISD.STRICT_FADD, loc, mDAG.GetVTList(destVT, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1, fudgeInReg));
			chain = result.GetValue(1);
			return result;
		}
		return mDAG.GetNode(ISD.FADD, loc, destVT, tmp1, fudgeInReg);
	}

	/// This function is responsible for legalizing a
	/// *INT_TO_FP operation of the specified operand when the target requests that
	/// we promote it.  At this point, we know that the result and operand types are
	/// legal for the target, and that there is a legal UINT_TO_FP or SINT_TO_FP
	/// operation that takes a larger input.
	void PromoteLegalINTTOFP(SDNode n, SDLoc loc, List<SDValue> results)
	{
		let isStrict = n.IsStrictFPOpcode;
		let isSigned = (n.mOpcode == ISD.SINT_TO_FP) || (n.mOpcode == ISD.STRICT_SINT_TO_FP);
		let destVT = n.GetType(0);
		let legalOp = n[isStrict ? 1 : 0];
		int32 uIntOp = isStrict ? ISD.STRICT_UINT_TO_FP : ISD.UINT_TO_FP;
		int32 sIntOp = isStrict ? ISD.STRICT_SINT_TO_FP : ISD.SINT_TO_FP;
		// First step, figure out the appropriate *INT_TO_FP operation to use.
		var newInTy = legalOp.Type;
		int32 opToUse = 0;
		// Scan for the appropriate larger type to use.
		while (true)
		{
			newInTy = (MVT)(newInTy.Simple + 1);
			// If the target supports SINT_TO_FP of this type, use it.
			if (mTLI.IsOperationLegalOrCustom(sIntOp, newInTy))
			{
				opToUse = sIntOp;
				break;
			}
			if (isSigned)
				continue;
			// If the target supports UINT_TO_FP of this type, use it.
			if (mTLI.IsOperationLegalOrCustom(uIntOp, newInTy))
			{
				opToUse = uIntOp;
				break;
			}
			// Otherwise, try a larger type.
		}
		// Okay, we found the operation and type to use.  Zero extend our input to the
		// desired type then run the operation on it.
		if (isStrict)
		{
			let res = mDAG.GetNode(opToUse, loc, mDAG.GetVTList(destVT, MVT.Other), SDValue[?](n[0], mDAG.GetNode(isSigned ?
				ISD.SIGN_EXTEND : ISD.ZERO_EXTEND, loc, newInTy, legalOp)));
			results.Add(res);
			results.Add(res.GetValue(1));
			return;
		}
		results.Add(mDAG.GetNode(opToUse, loc, destVT, mDAG.GetNode(isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND, loc, newInTy, legalOp)));
	}

	/// This function is responsible for legalizing a
	/// FP_TO_*INT operation of the specified operand when the target requests that
	/// we promote it.  At this point, we know that the result and operand types are
	/// legal for the target, and that there is a legal FP_TO_UINT or FP_TO_SINT
	/// operation that returns a larger result.
	void PromoteLegalFPTOINT(SDNode n, SDLoc loc, List<SDValue> results)
	{
		let isStrict = n.IsStrictFPOpcode;
		let isSigned = (n.mOpcode == ISD.FP_TO_SINT) || (n.mOpcode == ISD.STRICT_FP_TO_SINT);
		let destVT = n.GetType(0);
		let legalOp = n[isStrict ? 1 : 0];
		// First step, figure out the appropriate FP_TO*INT operation to use.
		var newOutTy = destVT;
		int32 opToUse = 0;
		// Scan for the appropriate larger type to use.
		while (true)
		{
			newOutTy = (MVT)(newOutTy.Simple + 1);
			// A larger signed type can hold all unsigned values of the requested type,
			// so using FP_TO_SINT is valid
			opToUse = isStrict ? ISD.STRICT_FP_TO_SINT : ISD.FP_TO_SINT;
			if (mTLI.IsOperationLegalOrCustom(opToUse, newOutTy))
				break;
			// However, if the value may be < 0.0, we *must* use some FP_TO_SINT.
			opToUse = isStrict ? ISD.STRICT_FP_TO_UINT : ISD.FP_TO_UINT;
			if (!isSigned && mTLI.IsOperationLegalOrCustom(opToUse, newOutTy))
				break;
			// Otherwise, try a larger type.
		}
		// Okay, we found the operation and type to use.
		SDValue operation = default;
		if (isStrict)
		{
			let vts = mDAG.GetVTList(newOutTy, MVT.Other);
			operation = mDAG.GetNode(opToUse, loc, vts, n[0], legalOp);
		}
		else
			operation = mDAG.GetNode(opToUse, loc, newOutTy, legalOp);
		// Truncate the result of the extended FP_TO_*INT operation to the desired
		// size.
		let trunc = mDAG.GetNode(ISD.TRUNCATE, loc, destVT, operation);
		results.Add(trunc);
		if (isStrict)
			results.Add(operation.GetValue(1));
	}

	/// Promote FP_TO_*INT_SAT operation to a larger result type. At this point
	/// the result and operand types are legal and there must be a legal
	/// FP_TO_*INT_SAT operation for a larger result type.
	SDValue PromoteLegalFPTOINTSAT(SDNode node, SDLoc loc)
	{
		int32 opcode = node.mOpcode;
		// Scan for the appropriate larger type to use.
		var newOutTy = node.GetType(0);
		while (true)
		{
			newOutTy = (MVT)(newOutTy.Simple + 1);
			if (mTLI.IsOperationLegalOrCustom(opcode, newOutTy))
				break;
		}
		// Saturation width is determined by second operand, so we don't have to
		// perform any fixup and can directly truncate the result.
		let result = mDAG.GetNode(opcode, loc, newOutTy, node[0], node[1]);
		return mDAG.GetNode(ISD.TRUNCATE, loc, node.GetType(0), result);
	}

	/// Open code the operations for PARITY of the specified operation.
	SDValue ExpandPARITY(SDValue op, SDLoc loc)
	{
		let type = op.Type;
		let shVT = mTLI.GetShiftAmountTy(type, mDAG.mDataLayout);
		int sz = type.ScalarBits;
		// If CTPOP is legal, use it. Otherwise use shifts and xor.
		SDValue result = default;
		if (mTLI.IsOperationLegalOrPromote(ISD.CTPOP, type))
			result = mDAG.GetNode(ISD.CTPOP, loc, type, op);
		else
		{
			result = op;
			for (var i = MathExtras.Log2Ceil((uint32)sz); i != 0; )
			{
				let shift = mDAG.GetNode(ISD.SRL, loc, type, result, mDAG.GetConstant(((uint64)1) << --i, loc, shVT));
				result = mDAG.GetNode(ISD.XOR, loc, type, result, shift);
			}
		}
		return mDAG.GetNode(ISD.AND, loc, type, result, mDAG.GetConstant(1, loc, type));
	}

	SDValue PromoteReduction(SDNode node)
	{
		let isVPOpcode = ISD.IsVPOpcode(node.mOpcode);
		let vecVT = isVPOpcode ? node[1].SimpleType : node[0].SimpleType;
		let newVecVT = mTLI.GetTypeToPromoteTo(node.mOpcode, vecVT);
		let scalarVT = node.GetSimpleType(0);
		let newScalarVT = newVecVT.Scalar;
		SDLoc loc = node;
		let operands = scope List<SDValue>()..Resize(node.NumOperands);
		// FIXME: Support integer.
		for (int j = 0; j != node.NumOperands; j++)
		{
			if (node[j].Type.IsVector && !(isVPOpcode && ((ISD.GetVPMaskIndex(node.mOpcode) ?? -1) == j)))
			{
				// Skip mask operand.
				// promote the vector operand.
				// FIXME: Support integer.
				operands[j] = mDAG.GetNode(ISD.FP_EXTEND, loc, newVecVT, node[j]);
			}
			else if (node[j].Type.IsFloatingPoint)
			{
				// promote the initial value.
				operands[j] = mDAG.GetNode(ISD.FP_EXTEND, loc, newScalarVT, node[j]);
			}
			else
			{
				operands[j] = node[j];
				// Skip VL operand.
			}
		}
		let res = mDAG.GetNode(node.mOpcode, loc, newScalarVT, operands, node.mFlags);
		return mDAG.GetNode(ISD.FP_ROUND, loc, scalarVT, res, mDAG.GetIntPtrConstant(0, loc, true));
	}

	bool ExpandNode(SDNode node)
	{
		let results = scope List<SDValue>();
		SDLoc loc = node;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		bool needInvert = false;
		switch (node.mOpcode)
		{
		case ISD.ABS:
			if ((tmp1 = mTLI.ExpandABS(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.ABDS, ISD.ABDU:
			if ((tmp1 = mTLI.ExpandABD(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU:
			if ((tmp1 = mTLI.ExpandAVG(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.CTPOP:
			if ((tmp1 = mTLI.ExpandCTPOP(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.CTLZ, ISD.CTLZ_ZERO_UNDEF:
			if ((tmp1 = mTLI.ExpandCTLZ(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF:
			if ((tmp1 = mTLI.ExpandCTTZ(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.BITREVERSE:
			if ((tmp1 = mTLI.ExpandBITREVERSE(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.BSWAP:
			if ((tmp1 = mTLI.ExpandBSWAP(node, mDAG)).IsValid)
				results.Add(tmp1);
		case ISD.PARITY:
			results.Add(ExpandPARITY(node[0], loc));
		case ISD.FRAMEADDR, ISD.RETURNADDR, ISD.FRAME_TO_ARGS_OFFSET:
			results.Add(mDAG.GetConstant(0, loc, node.GetType(0)));
		case ISD.EH_DWARF_CFA:
			let cfaArg = mDAG.GetSExtOrTrunc(node[0], loc, mTLI.GetPointerTy(mDAG.mDataLayout));
			let offset = mDAG.GetNode(ISD.ADD, loc, cfaArg.Type, mDAG.GetNode(ISD.FRAME_TO_ARGS_OFFSET, loc, cfaArg.Type), cfaArg);
			let fa = mDAG.GetNode(ISD.FRAMEADDR, loc, mTLI.GetPointerTy(mDAG.mDataLayout), mDAG.GetConstant(0, loc, mTLI.GetPointerTy(mDAG.mDataLayout)));
			results.Add(mDAG.GetNode(ISD.ADD, loc, fa.Type, fa, offset));
		case ISD.GET_ROUNDING:
			results.Add(mDAG.GetConstant(1, loc, node.GetType(0)));
			results.Add(node[0]);
		case ISD.EH_RETURN, ISD.EH_LABEL, ISD.PREFETCH, ISD.VAEND, ISD.EH_SJLJ_LONGJMP:
			results.Add(node[0]);
		case ISD.READCYCLECOUNTER, ISD.READSTEADYCOUNTER:
			for (int extra = node.NumValues - 1; extra > 0; extra--)
			results.Add(mDAG.GetConstant(0, loc, node.GetType(0)));
			results.Add(node[0]);
		case ISD.EH_SJLJ_SETJMP:
			results.Add(mDAG.GetConstant(0, loc, MVT.i32));
			results.Add(node[0]);
		case ISD.ATOMIC_LOAD:
			// There is no libcall for atomic load; fake it with ATOMIC_CMP_SWAP.
			let zero = mDAG.GetConstant(0, loc, node.GetType(0));
			let vts = mDAG.GetVTList(node.GetType(0), MVT.Other);
			let swap = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP, loc, ((AtomicSDNode)node).mMemoryVT, vts, node[0], node[1], zero, zero,
				((AtomicSDNode)node).mMMO);
			results.Add(swap.GetValue(0));
			results.Add(swap.GetValue(1));
		case ISD.ATOMIC_STORE:
			// There is no libcall for atomic store; fake it with ATOMIC_SWAP.
			let swap = mDAG.GetAtomic(ISD.ATOMIC_SWAP, loc, ((AtomicSDNode)node).mMemoryVT, node[0], node[2], node[1], ((AtomicSDNode)node).mMMO);
			results.Add(swap.GetValue(1));
		case ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS:
			// Expanding an ATOMIC_CMP_SWAP_WITH_SUCCESS produces an ATOMIC_CMP_SWAP and
			// splits out the success value as a comparison. Expanding the resulting
			// ATOMIC_CMP_SWAP will produce a libcall.
			let vts = mDAG.GetVTList(node.GetType(0), MVT.Other);
			let res = mDAG.GetAtomicCmpSwap(ISD.ATOMIC_CMP_SWAP, loc, ((AtomicSDNode)node).mMemoryVT, vts, node[0], node[1], node[2], node[3],
				((MemSDNode)node).mMMO);
			var extRes = res;
			var lhs = res;
			var rhs = node[1];
			let atomicType = ((AtomicSDNode)node).mMemoryVT;
			let outerType = node.GetType(0);
			switch (mTLI.GetExtendForAtomicOps())
			{
			case ISD.SIGN_EXTEND:
				lhs = mDAG.GetNode(ISD.AssertSext, loc, outerType, res, mDAG.GetValueType(atomicType));
				rhs = mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, outerType, node[2], mDAG.GetValueType(atomicType));
				extRes = lhs;
			case ISD.ZERO_EXTEND:
				lhs = mDAG.GetNode(ISD.AssertZext, loc, outerType, res, mDAG.GetValueType(atomicType));
				rhs = mDAG.GetZeroExtendInReg(node[2], loc, atomicType);
				extRes = lhs;
			case ISD.ANY_EXTEND:
				lhs = mDAG.GetZeroExtendInReg(res, loc, atomicType);
				rhs = mDAG.GetZeroExtendInReg(node[2], loc, atomicType);
			default:
				Runtime.FatalError("Invalid atomic op extension");
			}
			let success = mDAG.GetSetCC(loc, node.GetType(1), lhs, rhs, CondCode.SETEQ);
			results.Add(extRes.GetValue(0));
			results.Add(success);
			results.Add(res.GetValue(1));
		case ISD.ATOMIC_LOAD_SUB:
			SDLoc loc = node;
			let type = node.GetType(0);
			var rhs = node[2];
			let an = (AtomicSDNode)node;
			if ((rhs.mNode.mOpcode == ISD.SIGN_EXTEND_INREG) && (((VTSDNode)rhs.mNode[1].mNode).mVT == an.mMemoryVT))
				rhs = rhs.mNode[0];
			let newRHS = mDAG.GetNode(ISD.SUB, loc, type, mDAG.GetConstant(0, loc, type), rhs);
			let res = mDAG.GetAtomic(ISD.ATOMIC_LOAD_ADD, loc, an.mMemoryVT, node[0], node[1], newRHS, an.mMMO);
			results.Add(res);
			results.Add(res.GetValue(1));
		case ISD.DYNAMIC_STACKALLOC:
			ExpandDYNAMICSTACKALLOC(node, results);
		case ISD.MERGE_VALUES:
			for (int i < node.NumValues)
				results.Add(node[i]);
		case ISD.POISON, ISD.UNDEF:
			let type = node.GetType(0);
			if (type.IsInteger)
				results.Add(mDAG.GetConstant(0, loc, type));
			else
				results.Add(mDAG.GetConstantFP(0, loc, type));
		case ISD.STRICT_FP_ROUND:
			if (mTLI.mIsStrictFPEnabled)
				break;
			// We might as well mutate to FP_ROUND when FP_ROUND operation is legal
			// since this operation is more efficient than stack operation.
			if (mTLI.GetStrictFPOperationAction(node.mOpcode, node.GetType(0)) == .Legal)
				break;
			// We fall back to use stack operation when the FP_ROUND operation
			// isn't available.
			if ((tmp1 = EmitStackConvert(node[1], node.GetType(0), node.GetType(0), loc, node[0])).IsValid)
			{
				ReplaceNode(node, tmp1.mNode);
				return true;
			}
		case ISD.FP_ROUND:
			if ((tmp1 = mTLI.ExpandFPROUND(node, mDAG)).IsValid)
			{
				results.Add(tmp1);
				break;
			}
			fallthrough;
		case ISD.BITCAST:
			if ((tmp1 = EmitStackConvert(node[0], node.GetType(0), node.GetType(0), loc)).IsValid)
				results.Add(tmp1);
		case ISD.STRICT_FP_EXTEND:
			if (mTLI.mIsStrictFPEnabled)
				break;
			// We might as well mutate to FP_EXTEND when FP_EXTEND operation is legal
			// since this operation is more efficient than stack operation.
			if (mTLI.GetStrictFPOperationAction(node.mOpcode, node.GetType(0)) == .Legal)
				break;
			// We fall back to use stack operation when the FP_EXTEND operation
			// isn't available.
			if ((tmp1 = EmitStackConvert(node[1], node[1].Type, node.GetType(0), loc, node[0])).IsValid)
			{
				ReplaceNode(node, tmp1.mNode);
				return true;
			}
		case ISD.FP_EXTEND:
			let op = node[0];
			let srcVT = op.Type;
			let dstVT = node.GetType(0);
			if (srcVT.Scalar == MVT.bf16)
			{
				results.Add(mDAG.GetNode(ISD.BF16_TO_FP, node, dstVT, op));
				break;
			}
			if ((tmp1 = EmitStackConvert(op, srcVT, dstVT, loc)).IsValid)
				results.Add(tmp1);
		case ISD.BF16_TO_FP:
			// Always expand bf16 to f32 casts, they lower to ext + shift.
			// Note that the operand of this code can be bf16 or an integer type in case
			// bf16 is not supported on the target and was softened.
			var op = node[0];
			if (op.Type == MVT.bf16)
				op = mDAG.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, mDAG.GetNode(ISD.BITCAST, loc, MVT.i16, op));
			else
				op = mDAG.GetAnyExtOrTrunc(op, loc, MVT.i32);
			op = mDAG.GetNode(ISD.SHL, loc, MVT.i32, op, mDAG.GetShiftAmountConstant(16, MVT.i32, loc));
			op = mDAG.GetNode(ISD.BITCAST, loc, MVT.f32, op);
			// Add fp_extend in case the output is bigger than f32.
			if (node.GetType(0) != MVT.f32)
				op = mDAG.GetNode(ISD.FP_EXTEND, loc, node.GetType(0), op);
			results.Add(op);
		case ISD.FP_TO_BF16:
			var op = node[0];
			if (op.Type != MVT.f32)
				op = mDAG.GetNode(ISD.FP_ROUND, loc, MVT.f32, op, mDAG.GetIntPtrConstant(0, loc, true));
			// Certain SNaNs will turn into infinities if we do a simple shift right.
			if (!mDAG.IsKnownNeverSNaN(op))
				op = mDAG.GetNode(ISD.FCANONICALIZE, loc, MVT.f32, op, node.mFlags);
			op = mDAG.GetNode(ISD.SRL, loc, MVT.i32, mDAG.GetNode(ISD.BITCAST, loc, MVT.i32, op), mDAG.GetShiftAmountConstant(16, MVT.i32, loc));
			// The result of this node can be bf16 or an integer type in case bf16 is
			// not supported on the target and was softened to i16 for storage.
			if (node.GetType(0) == MVT.bf16)
				op = mDAG.GetNode(ISD.BITCAST, loc, MVT.bf16, mDAG.GetNode(ISD.TRUNCATE, loc, MVT.i16, op));
			else
				op = mDAG.GetAnyExtOrTrunc(op, loc, node.GetType(0));
			results.Add(op);
		case ISD.FCANONICALIZE:
			// This implements llvm.canonicalize.f* by multiplication with 1.0, as
			// suggested in
			// https://llvm.org/docs/LangRef.html#llvm-canonicalize-intrinsic.
			// It uses strict_fp operations even outside a strict_fp context in order
			// to guarantee that the canonicalization is not optimized away by later
			// passes. The result chain introduced by that is intentionally ignored
			// since no ordering requirement is intended here.
			// Create strict multiplication by 1.0.
			let operand = node[0];
			let type = operand.Type;
			let one = mDAG.GetConstantFP(1.0, loc, type);
			let chain = mDAG.EntryNode;
			// Propagate existing flags on canonicalize, and additionally set
			// NoFPExcept.
			var canonicalizeFlags = node.mFlags;
			canonicalizeFlags = canonicalizeFlags.With(.NoFPExcept, true);
			let mul = mDAG.GetNode(ISD.STRICT_FMUL, loc, mDAG.GetVTList(type, MVT.Other), SDValue[?](chain, operand, one), canonicalizeFlags);
			results.Add(mul);
		case ISD.SIGN_EXTEND_INREG:
			let extraVT = ((VTSDNode)node[1].mNode).mVT;
			let type = node.GetType(0);
			// An in-register sign-extend of a boolean is a negation:
			// 'true' (1) sign-extended is -1.
			// 'false' (0) sign-extended is 0.
			// However, we must mask the high bits of the source operand because the
			// SIGN_EXTEND_INREG does not guarantee that the high bits are already zero.
			// TODO: Do this for vectors too?
			if (extraVT.IsScalarInteger && (extraVT.Bits == 1))
			{
				let one = mDAG.GetConstant(1, loc, type);
				let and = mDAG.GetNode(ISD.AND, loc, type, node[0], one);
				let zero = mDAG.GetConstant(0, loc, type);
				let neg = mDAG.GetNode(ISD.SUB, loc, type, zero, and);
				results.Add(neg);
				break;
			}
			// NOTE: we could fall back on load/store here too for targets without
			// SRA.  However, it is doubtful that any exist.
			int bitsDiff = type.ScalarBits - extraVT.ScalarBits;
			let shiftCst = mDAG.GetShiftAmountConstant((uint64)bitsDiff, type, loc);
			tmp1 = mDAG.GetNode(ISD.SHL, loc, type, node[0], shiftCst);
			tmp1 = mDAG.GetNode(ISD.SRA, loc, type, tmp1, shiftCst);
			results.Add(tmp1);
		case ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP:
			if (mTLI.ExpandUINTTOFP(node, ref tmp1, ref tmp2, mDAG))
			{
				results.Add(tmp1);
				if (node.IsStrictFPOpcode)
					results.Add(tmp2);
				break;
			}
			fallthrough;
		case ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP:
			if ((tmp1 = ExpandLegalINTTOFP(node, ref tmp2)).IsValid)
			{
				results.Add(tmp1);
				if (node.IsStrictFPOpcode)
					results.Add(tmp2);
			}
		case ISD.FP_TO_SINT:
			if (mTLI.ExpandFPTOSINT(node, ref tmp1, mDAG))
				results.Add(tmp1);
		case ISD.STRICT_FP_TO_SINT:
			if (mTLI.ExpandFPTOSINT(node, ref tmp1, mDAG))
			{
				ReplaceNode(node, tmp1.mNode);
				return true;
			}
		case ISD.FP_TO_UINT:
			if (mTLI.ExpandFPTOUINT(node, ref tmp1, ref tmp2, mDAG))
				results.Add(tmp1);
		case ISD.STRICT_FP_TO_UINT:
			if (mTLI.ExpandFPTOUINT(node, ref tmp1, ref tmp2, mDAG))
			{
				// Relink the chain.
				mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 1), tmp2);
				// Replace the new UINT result.
				ReplaceNodeWithValue(SDValue(node, 0), tmp1);
				return true;
			}
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			results.Add(mTLI.ExpandFPTOINTSAT(node, mDAG));
		case ISD.LROUND, ISD.LLROUND:
			let arg = node[0];
			let argVT = arg.Type;
			let resVT = node.GetType(0);
			SDLoc loc = node;
			let roundNode = mDAG.GetNode(ISD.FROUND, loc, argVT, arg);
			results.Add(mDAG.GetNode(ISD.FP_TO_SINT, loc, resVT, roundNode));
		case ISD.VAARG:
			results.Add(mDAG.ExpandVAArg(node));
			results.Add(results[0].GetValue(1));
		case ISD.VACOPY:
			results.Add(mDAG.ExpandVACopy(node));
		case ISD.EXTRACT_VECTOR_ELT:
			if ((node[0].Type.Count == 1))
				tmp1 = mDAG.GetNode(ISD.BITCAST, loc, node.GetType(0), node[0]);
			else
				tmp1 = ExpandExtractFromVectorThroughStack(SDValue(node, 0));
			results.Add(tmp1);
		case ISD.EXTRACT_SUBVECTOR:
			results.Add(ExpandExtractFromVectorThroughStack(SDValue(node, 0)));
		case ISD.INSERT_SUBVECTOR:
			results.Add(ExpandInsertToVectorThroughStack(SDValue(node, 0)));
		case ISD.CONCAT_VECTORS:
			let vectorValueType = node[0].Type;
			if (vectorValueType.IsScalableVector || mTLI.IsOperationExpand(ISD.EXTRACT_VECTOR_ELT, vectorValueType))
				results.Add(ExpandVectorBuildThroughStack(node));
			else
				results.Add(ExpandConcatVectors(node));
		case ISD.SCALAR_TO_VECTOR:
			results.Add(ExpandSCALARTOVECTOR(node));
		case ISD.INSERT_VECTOR_ELT:
			results.Add(ExpandINSERTVECTORELT(SDValue(node, 0)));
		case ISD.VECTOR_SHUFFLE:
			let newMask = scope List<int32>();
			var mask = ((ShuffleVectorSDNode)node).Mask;
			var type = node.GetType(0);
			var eltVT = type.Scalar;
			var op0 = node[0];
			var op1 = node[1];
			if (!mTLI.IsTypeLegal(eltVT))
			{
				let newEltVT = mTLI.GetTypeToTransformTo(eltVT);
				// BUILD_VECTOR operands are allowed to be wider than the element type.
				// But if NewEltVT is smaller that EltVT the BUILD_VECTOR does not accept
				// it.
				if (newEltVT.BitsLT(eltVT))
				{
					// Convert shuffle node.
					// If original node was v4i64 and the new EltVT is i32,
					// cast operands to v8i32 and re-build the mask.
					// Calculate new VT, the size of the new VT should be equal to original.
					let newVT = EVT.Vector(newEltVT, type.Bits / newEltVT.Bits);
					// cast operands to new VT
					op0 = mDAG.GetNode(ISD.BITCAST, loc, newVT, op0);
					op1 = mDAG.GetNode(ISD.BITCAST, loc, newVT, op1);
					// Convert the shuffle mask
					int factor = newVT.Count / type.Count;
					// EltVT gets smaller
					for (int i = 0; i < type.Count; i++)
					{
						if (mask[i] < 0)
						{
							for (int fi = 0; fi < factor; fi++)
								newMask.Add(mask[i]);
						}
						else
						{
							for (int fi = 0; fi < factor; fi++)
								newMask.Add((int32)((mask[i] * factor) + fi));
						}
					}
					mask = newMask;
					type = newVT;
				}
				eltVT = newEltVT;
			}
			let numElems = type.Count;
			let ops = scope List<SDValue>();
			for (int i = 0; i != numElems; i++)
			{
				if (mask[i] < 0)
				{
					ops.Add(mDAG.GetUndef(eltVT));
					continue;
				}
				let idx = mask[i];
				if (idx < numElems)
					ops.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, op0, mDAG.GetVectorIdxConstant((uint64)idx, loc)));
				else
					ops.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, op1, mDAG.GetVectorIdxConstant((uint64)(idx - numElems), loc)));
			}
			tmp1 = mDAG.GetBuildVector(type, loc, ops);
			// We may have changed the BUILD_VECTOR type. Cast it back to the Node type.
			tmp1 = mDAG.GetNode(ISD.BITCAST, loc, node.GetType(0), tmp1);
			results.Add(tmp1);
		case ISD.VECTOR_SPLICE_LEFT, ISD.VECTOR_SPLICE_RIGHT:
			results.Add(mTLI.ExpandVectorSplice(node, mDAG));
		case ISD.VECTOR_DEINTERLEAVE:
			let factor = node.NumOperands;
			if ((factor <= 2) || !MathExtras.IsPowerOf2((uint32)factor))
				break;
			let ops = scope List<SDValue>(node.Operands);
			let vecVT = node.GetType(0);
			let halfVTs = scope List<EVT>()..Resize(factor / 2, vecVT);
			// Deinterleave at Factor/2 so each result contains two factors interleaved:
			// a0b0 c0d0 a1b1 c1d1 -> [a0c0 b0d0] [a1c1 b1d1]
			let l = mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, halfVTs, Span<SDValue>(ops.Ptr, factor / 2));
			let r = mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, halfVTs, Span<SDValue>(ops.Ptr + (ops.Count - (factor / 2)), factor / 2));
			results.Resize(factor);
			// Deinterleave the 2 factors out:
			// [a0c0 a1c1] [b0d0 b1d1] -> a0a1 b0b1 c0c1 d0d1
			for (int i < factor / 2)
			{
				let deinterleave = mDAG.GetNode(ISD.VECTOR_DEINTERLEAVE, loc, mDAG.GetVTList(vecVT, vecVT), SDValue[?](l.GetValue(i), r.GetValue(i)));
				results[i] = deinterleave.GetValue(0);
				results[i + (factor / 2)] = deinterleave.GetValue(1);
			}
		case ISD.VECTOR_INTERLEAVE:
			let factor = node.NumOperands;
			if ((factor <= 2) || !MathExtras.IsPowerOf2((uint32)factor))
				break;
			let vecVT = node.GetType(0);
			let halfVTs = scope List<EVT>()..Resize(factor / 2, vecVT);
			let lOps = scope List<SDValue>();
			let rOps = scope List<SDValue>();
			// Interleave so we have 2 factors per result:
			// a0a1 b0b1 c0c1 d0d1 -> [a0c0 b0d0] [a1c1 b1d1]
			for (int i < factor / 2)
			{
				let interleave = mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, mDAG.GetVTList(vecVT, vecVT), SDValue[?](node[i], node[i + (factor / 2)]));
				lOps.Add(interleave.GetValue(0));
				rOps.Add(interleave.GetValue(1));
			}
			// Interleave at Factor/2:
			// [a0c0 b0d0] [a1c1 b1d1] -> a0b0 c0d0 a1b1 c1d1
			let l = mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, halfVTs, lOps);
			let r = mDAG.GetNode(ISD.VECTOR_INTERLEAVE, loc, halfVTs, rOps);
			for (int i < factor / 2)
				results.Add(l.GetValue(i));
			for (int i < factor / 2)
				results.Add(r.GetValue(i));
		case ISD.EXTRACT_ELEMENT:
			let opTy = node[0].Type;
			if (node.GetConstantOperand(1) != 0)
			{
				// 1 -> Hi
				tmp1 = mDAG.GetNode(ISD.SRL, loc, opTy, node[0], mDAG.GetShiftAmountConstant((uint64)(opTy.Bits / 2), opTy, loc));
				tmp1 = mDAG.GetNode(ISD.TRUNCATE, loc, node.GetType(0), tmp1);
			}
			else
			{
				// 0 -> Lo
				tmp1 = mDAG.GetNode(ISD.TRUNCATE, loc, node.GetType(0), node[0]);
			}
			results.Add(tmp1);
		case ISD.STACKADDRESS, ISD.STACKSAVE:
			let sp = mTLI.GetStackPointerRegisterToSaveRestore();
			if (sp.IsValid)
			{
				results.Add(mDAG.GetCopyFromReg(node[0], loc, sp, node.GetType(0)));
				results.Add(results[0].GetValue(1));
			}
			else
			{
				CodeGenError.Fatal((node.mOpcode == ISD.STACKADDRESS) ? "llvm.stackaddress is not supported on this target" :
					"llvm.stacksave is not supported on this target");
			}
		case ISD.STACKRESTORE:
			let sp = mTLI.GetStackPointerRegisterToSaveRestore();
			if (sp.IsValid)
				results.Add(mDAG.GetCopyToReg(node[0], loc, sp, node[1]));
			else
				results.Add(node[0]);
		case ISD.GET_DYNAMIC_AREA_OFFSET:
			results.Add(mDAG.GetConstant(0, loc, node.GetType(0)));
			results.Add(results[0].GetValue(0));
		case ISD.FCOPYSIGN:
			results.Add(ExpandFCOPYSIGN(node));
		case ISD.FNEG:
			results.Add(ExpandFNEG(node));
		case ISD.FABS:
			results.Add(ExpandFABS(node));
		case ISD.IS_FPCLASS:
			let test = (FPClassTest)node.GetConstantOperand(1);
			let expanded = mTLI.ExpandISFPCLASS(node.GetType(0), node[0], test, node.mFlags, node, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX:
			// Expand Y = MAX(A, B) -> Y = (A > B) ? A : B
			CondCode pred = default;
			switch (node.mOpcode)
			{
			case ISD.SMAX:
				pred = CondCode.SETGT;
			case ISD.SMIN:
				pred = CondCode.SETLT;
			case ISD.UMAX:
				pred = CondCode.SETUGT;
			case ISD.UMIN:
				pred = CondCode.SETULT;
			default:
				Runtime.FatalError("How did we get here?");
			}
			tmp1 = node[0];
			tmp2 = node[1];
			tmp1 = mDAG.GetSelectCC(loc, tmp1, tmp2, tmp1, tmp2, pred);
			results.Add(tmp1);
		case ISD.FMINNUM, ISD.FMAXNUM:
			let expanded = mTLI.ExpandFMINNUMFMAXNUM(node, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.FMINIMUM, ISD.FMAXIMUM:
			let expanded = mTLI.ExpandFMINIMUMFMAXIMUM(node, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM:
			results.Add(mTLI.ExpandFMINIMUMNUMFMAXIMUMNUM(node, mDAG));
		case ISD.FSIN, ISD.FCOS:
			let type = node.GetType(0);
			// Turn fsin / fcos into ISD::FSINCOS node if there are a pair of fsin /
			// fcos which share the same operand and both are used.
			if ((mTLI.IsOperationLegal(ISD.FSINCOS, type) || IsSinCosLibcallAvailable(node, mTLI)) && UseSinCos(node))
			{
				let vts = mDAG.GetVTList(type, type);
				tmp1 = mDAG.GetNode(ISD.FSINCOS, loc, vts, node[0]);
				if (node.mOpcode == ISD.FCOS)
					tmp1 = tmp1.GetValue(1);
				results.Add(tmp1);
			}
		case ISD.FLDEXP, ISD.STRICT_FLDEXP:
			let type = node.GetType(0);
			let lc = RTLIB.GetFP("LDEXP", type);
			// Use the LibCall instead, it is very likely faster
			// FIXME: Use separate LibCall action.
			if (mTLI.HasLibcall(lc))
				break;
			let expanded = ExpandLdexp(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				if (node.mOpcode == ISD.STRICT_FLDEXP)
					results.Add(expanded.GetValue(1));
			}
		case ISD.FFREXP:
			let lc = RTLIB.GetFP("FREXP", node.GetType(0));
			// Use the LibCall instead, it is very likely faster
			// FIXME: Use separate LibCall action.
			if (mTLI.HasLibcall(lc))
				break;
			let expanded = ExpandFrexp(node);
			if (expanded.IsValid)
			{
				results.Add(expanded);
				results.Add(expanded.GetValue(1));
			}
		case ISD.FSINCOS:
			if (IsSinCosLibcallAvailable(node, mTLI))
				break;
			let type = node.GetType(0);
			let op = node[0];
			let flags = node.mFlags;
			tmp1 = mDAG.GetNode(ISD.FSIN, loc, type, op, flags);
			tmp2 = mDAG.GetNode(ISD.FCOS, loc, type, op, flags);
			results.AddRange(SDValue[?](tmp1, tmp2));
		case ISD.FMAD:
			Runtime.FatalError("Illegal fmad should never be formed");
		case ISD.FP16_TO_FP:
			if (node.GetType(0) != MVT.f32)
			{
				// We can extend to types bigger than f32 in two steps without changing
				// the result. Since "f16 -> f32" is much more commonly available, give
				// CodeGen the option of emitting that before resorting to a libcall.
				let res = mDAG.GetNode(ISD.FP16_TO_FP, loc, MVT.f32, node[0]);
				results.Add(mDAG.GetNode(ISD.FP_EXTEND, loc, node.GetType(0), res));
			}
		case ISD.STRICT_BF16_TO_FP, ISD.STRICT_FP16_TO_FP:
			if (node.GetType(0) != MVT.f32)
			{
				// We can extend to types bigger than f32 in two steps without changing
				// the result. Since "f16 -> f32" is much more commonly available, give
				// CodeGen the option of emitting that before resorting to a libcall.
				var res = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(MVT.f32, MVT.Other), SDValue[?](node[0], node[1]));
				res = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(node.GetType(0), MVT.Other), SDValue[?](res.GetValue(1), res));
				results.Add(res);
				results.Add(res.GetValue(1));
			}
		case ISD.FP_TO_FP16:
			if (node.mFlags.Has(.ApproximateFuncs) && !mTLI.UseSoftFloat)
			{
				let op = node[0];
				let svt = op.SimpleType;
				if (((svt == MVT.f64) || (svt == MVT.f80)) && mTLI.IsOperationLegalOrCustom(ISD.FP_TO_FP16, MVT.f32))
				{
					// Under fastmath, we can expand this node into a fround followed by
					// a float-half conversion.
					let floatVal = mDAG.GetNode(ISD.FP_ROUND, loc, MVT.f32, op, mDAG.GetIntPtrConstant(0, loc, true));
					results.Add(mDAG.GetNode(ISD.FP_TO_FP16, loc, node.GetType(0), floatVal));
				}
			}
		case ISD.ConstantFP:
			let cfp = (ConstantFPSDNode)node;
			// Check to see if this FP immediate is already legal.
			// If this is a legal constant, turn it into a TargetConstantFP node.
			if (!mTLI.IsFPImmLegal(cfp.APFValue))
				results.Add(ExpandConstantFP(cfp, true));
		case ISD.Constant:
			let cp = (ConstantSDNode)node;
			results.Add(ExpandConstant(cp));
		case ISD.FSUB:
			let type = node.GetType(0);
			if (mTLI.IsOperationLegalOrCustom(ISD.FADD, type) && mTLI.IsOperationLegalOrCustom(ISD.FNEG, type))
			{
				let flags = node.mFlags;
				tmp1 = mDAG.GetNode(ISD.FNEG, loc, type, node[1]);
				tmp1 = mDAG.GetNode(ISD.FADD, loc, type, node[0], tmp1, flags);
				results.Add(tmp1);
			}
		case ISD.SUB:
			let type = node.GetType(0);
			tmp1 = mDAG.GetNot(loc, node[1], type);
			tmp1 = mDAG.GetNode(ISD.ADD, loc, type, tmp1, mDAG.GetConstant(1, loc, type));
			results.Add(mDAG.GetNode(ISD.ADD, loc, type, node[0], tmp1));
		case ISD.UREM, ISD.SREM:
			if (mTLI.ExpandREM(node, ref tmp1, mDAG))
				results.Add(tmp1);
		case ISD.UDIV, ISD.SDIV:
			let isSigned = node.mOpcode == ISD.SDIV;
			int32 divRemOpc = isSigned ? ISD.SDIVREM : ISD.UDIVREM;
			let type = node.GetType(0);
			if (mTLI.IsOperationLegalOrCustom(divRemOpc, type))
			{
				let vts = mDAG.GetVTList(type, type);
				tmp1 = mDAG.GetNode(divRemOpc, loc, vts, node[0], node[1]);
				results.Add(tmp1);
			}
		case ISD.MULHU, ISD.MULHS:
			int32 expandOpcode = (node.mOpcode == ISD.MULHU) ? ISD.UMUL_LOHI : ISD.SMUL_LOHI;
			let type = node.GetType(0);
			let vts = mDAG.GetVTList(type, type);
			tmp1 = mDAG.GetNode(expandOpcode, loc, vts, node[0], node[1]);
			results.Add(tmp1.GetValue(1));
		case ISD.UMUL_LOHI, ISD.SMUL_LOHI:
			let lhs = node[0];
			let rhs = node[1];
			let type = lhs.Type;
			int32 mulhOpcode = (node.mOpcode == ISD.UMUL_LOHI) ? ISD.MULHU : ISD.MULHS;
			if (mTLI.IsOperationLegalOrCustom(mulhOpcode, type))
			{
				results.Add(mDAG.GetNode(ISD.MUL, loc, type, lhs, rhs));
				results.Add(mDAG.GetNode(mulhOpcode, loc, type, lhs, rhs));
				break;
			}
			let halves = scope List<SDValue>();
			let halfType = type.HalfSizedInteger;
			if (mTLI.ExpandMULLOHI(node.mOpcode, type, loc, lhs, rhs, halves, halfType, mDAG, MulExpansionKind.Always))
			{
				for (int i = 0; i < 2; i++)
				{
					let lo = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, halves[2 * i]);
					var hi = mDAG.GetNode(ISD.ANY_EXTEND, loc, type, halves[(2 * i) + 1]);
					let shift = mDAG.GetShiftAmountConstant((uint64)halfType.ScalarBits, type, loc);
					hi = mDAG.GetNode(ISD.SHL, loc, type, hi, shift);
					results.Add(mDAG.GetNode(ISD.OR, loc, type, lo, hi));
				}
				break;
			}
		case ISD.MUL:
			let type = node.GetType(0);
			let vts = mDAG.GetVTList(type, type);
			// See if multiply or divide can be lowered using two-result operations.
			// We just need the low half of the multiply; try both the signed
			// and unsigned forms. If the target supports both SMUL_LOHI and
			// UMUL_LOHI, form a preference by checking which forms of plain
			// MULH it supports.
			let hasSMULLOHI = mTLI.IsOperationLegalOrCustom(ISD.SMUL_LOHI, type);
			let hasUMULLOHI = mTLI.IsOperationLegalOrCustom(ISD.UMUL_LOHI, type);
			let hasMULHS = mTLI.IsOperationLegalOrCustom(ISD.MULHS, type);
			let hasMULHU = mTLI.IsOperationLegalOrCustom(ISD.MULHU, type);
			int32 opToUse = 0;
			if (hasSMULLOHI && !hasMULHS)
				opToUse = ISD.SMUL_LOHI;
			else if (hasUMULLOHI && !hasMULHU)
				opToUse = ISD.UMUL_LOHI;
			else if (hasSMULLOHI)
				opToUse = ISD.SMUL_LOHI;
			else if (hasUMULLOHI)
				opToUse = ISD.UMUL_LOHI;
			if (opToUse != 0)
			{
				results.Add(mDAG.GetNode(opToUse, loc, vts, node[0], node[1]));
				break;
			}
			SDValue lo = default;
			SDValue hi = default;
			let halfType = type.HalfSizedInteger;
			if (mTLI.IsOperationLegalOrCustom(ISD.ZERO_EXTEND, type) && mTLI.IsOperationLegalOrCustom(ISD.ANY_EXTEND, type) &&
				mTLI.IsOperationLegalOrCustom(ISD.SHL, type) && mTLI.IsOperationLegalOrCustom(ISD.OR, type) &&
				mTLI.ExpandMUL(node, ref lo, ref hi, halfType, mDAG, MulExpansionKind.OnlyLegalOrCustom))
			{
				lo = mDAG.GetNode(ISD.ZERO_EXTEND, loc, type, lo);
				hi = mDAG.GetNode(ISD.ANY_EXTEND, loc, type, hi);
				let shift = mDAG.GetShiftAmountConstant((uint64)halfType.Bits, type, loc);
				hi = mDAG.GetNode(ISD.SHL, loc, type, hi, shift);
				results.Add(mDAG.GetNode(ISD.OR, loc, type, lo, hi));
			}
		case ISD.FSHL, ISD.FSHR:
			let expanded = mTLI.ExpandFunnelShift(node, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.ROTL, ISD.ROTR:
			let expanded = mTLI.ExpandROT(node, true, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.CLMUL, ISD.CLMULR, ISD.CLMULH:
			let expanded = mTLI.ExpandCLMUL(node, mDAG);
			if (expanded.IsValid)
				results.Add(expanded);
		case ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT:
			results.Add(mTLI.ExpandAddSubSat(node, mDAG));
		case ISD.SCMP, ISD.UCMP:
			results.Add(mTLI.ExpandCMP(node, mDAG));
		case ISD.SSHLSAT, ISD.USHLSAT:
			results.Add(mTLI.ExpandShlSat(node, mDAG));
		case ISD.SMULFIX, ISD.SMULFIXSAT, ISD.UMULFIX, ISD.UMULFIXSAT:
			results.Add(mTLI.ExpandFixedPointMul(node, mDAG));
		case ISD.SDIVFIX, ISD.SDIVFIXSAT, ISD.UDIVFIX, ISD.UDIVFIXSAT:
			let v = mTLI.ExpandFixedPointDiv(node.mOpcode, node, node[0], node[1], (int)node.GetConstantOperand(2), mDAG);
			if (v.IsValid)
			{
				results.Add(v);
				break;
			}
			// FIXME: We might want to retry here with a wider type if we fail, if that
			// type is legal.
			// FIXME: Technically, so long as we only have sdivfixes where BW+Scale is
			// <= 128 (which is the case for all of the default Embedded-C types),
			// we will only get here with types and scales that we could always expand
			// if we were allowed to generate libcalls to division functions of illegal
			// type. But we cannot do that.
			Runtime.FatalError("Cannot expand DIVFIX!");
		case ISD.UADDO_CARRY, ISD.USUBO_CARRY:
			let lhs = node[0];
			let rhs = node[1];
			let carry = node[2];
			let isAdd = node.mOpcode == ISD.UADDO_CARRY;
			// Initial add of the 2 operands.
			int32 op = isAdd ? ISD.ADD : ISD.SUB;
			let type = lhs.Type;
			let sum = mDAG.GetNode(op, loc, type, lhs, rhs);
			// Initial check for overflow.
			let carryType = node.GetType(1);
			let setCCType = GetSetCCResultType(node.GetType(0));
			let cc = isAdd ? CondCode.SETULT : CondCode.SETUGT;
			let overflow = mDAG.GetSetCC(loc, setCCType, sum, lhs, cc);
			// Add of the sum and the carry.
			let one = mDAG.GetConstant(1, loc, type);
			let carryExt = mDAG.GetNode(ISD.AND, loc, type, mDAG.GetZExtOrTrunc(carry, loc, type), one);
			let sum2 = mDAG.GetNode(op, loc, type, sum, carryExt);
			// Second check for overflow. If we are adding, we can only overflow if the
			// initial sum is all 1s ang the carry is set, resulting in a new sum of 0.
			// If we are subtracting, we can only overflow if the initial sum is 0 and
			// the carry is set, resulting in a new sum of all 1s.
			let zero = mDAG.GetConstant(0, loc, type);
			var overflow2 = isAdd ? mDAG.GetSetCC(loc, setCCType, sum2, zero, CondCode.SETEQ) : mDAG.GetSetCC(loc, setCCType, sum, zero, CondCode.SETEQ);
			overflow2 = mDAG.GetNode(ISD.AND, loc, setCCType, overflow2, mDAG.GetZExtOrTrunc(carry, loc, setCCType));
			let resultCarry = mDAG.GetNode(ISD.OR, loc, setCCType, overflow, overflow2);
			results.Add(sum2);
			results.Add(mDAG.GetBoolExtOrTrunc(resultCarry, loc, carryType, type));
		case ISD.SADDO, ISD.SSUBO:
			SDValue result = default;
			SDValue overflow = default;
			mTLI.ExpandSADDSUBO(node, ref result, ref overflow, mDAG);
			results.Add(result);
			results.Add(overflow);
		case ISD.UADDO, ISD.USUBO:
			SDValue result = default;
			SDValue overflow = default;
			mTLI.ExpandUADDSUBO(node, ref result, ref overflow, mDAG);
			results.Add(result);
			results.Add(overflow);
		case ISD.UMULO, ISD.SMULO:
			SDValue result = default;
			SDValue overflow = default;
			if (mTLI.ExpandMULO(node, ref result, ref overflow, mDAG))
			{
				results.Add(result);
				results.Add(overflow);
			}
		case ISD.BUILD_PAIR:
			let pairTy = node.GetType(0);
			tmp1 = mDAG.GetNode(ISD.ZERO_EXTEND, loc, pairTy, node[0]);
			tmp2 = mDAG.GetNode(ISD.ANY_EXTEND, loc, pairTy, node[1]);
			tmp2 = mDAG.GetNode(ISD.SHL, loc, pairTy, tmp2, mDAG.GetShiftAmountConstant((uint64)(pairTy.Bits / 2), pairTy, loc));
			results.Add(mDAG.GetNode(ISD.OR, loc, pairTy, tmp1, tmp2));
		case ISD.SELECT:
			tmp1 = node[0];
			tmp2 = node[1];
			tmp3 = node[2];
			if (tmp1.Opcode == ISD.SETCC)
				tmp1 = mDAG.GetSelectCC(loc, tmp1[0], tmp1[1], tmp2, tmp3, ((CondCodeSDNode)tmp1[2].mNode).mCondition, node.mFlags);
			else
				tmp1 = mDAG.GetSelectCC(loc, tmp1, mDAG.GetConstant(0, loc, tmp1.Type), tmp2, tmp3, CondCode.SETNE, node.mFlags);
			results.Add(tmp1);
		case ISD.BR_JT:
			let chain = node[0];
			let table = node[1];
			var index = node[2];
			let jti = ((JumpTableSDNode)table.mNode).mIndex;
			let td = mDAG.mDataLayout;
			let pTy = mTLI.GetPointerTy(td);
			let entrySize = mDAG.mMF.mJumpTables.GetEntrySize(td);
			// For power-of-two jumptable entry sizes convert multiplication to a shift.
			// This transformation needs to be done here since otherwise the MIPS
			// backend will end up emitting a three instruction multiply sequence
			// instead of a single shift and MSP430 will call a runtime function.
			if (MathExtras.IsPowerOf2((uint32)entrySize))
				index = mDAG.GetNode(ISD.SHL, loc, index.Type, index, mDAG.GetConstant((uint64)MathExtras.Log2((uint32)entrySize), loc, index.Type));
			else
				index = mDAG.GetNode(ISD.MUL, loc, index.Type, index, mDAG.GetConstant((uint64)entrySize, loc, index.Type));
			var addr = mDAG.GetMemBasePlusOffset(table, index, loc);
			let memVT = EVT.Integer(entrySize * 8);
			let ld = mDAG.GetExtLoad(LoadExtType.SExtLoad, loc, pTy, chain, addr, MachinePointerInfo.JumpTable(mDAG.mMF), memVT);
			addr = ld;
			if (mTLI.IsJumpTableRelative)
			{
				// For PIC, the sequence is:
				// BRIND(RelocBase + load(Jumptable + index))
				// RelocBase can be JumpTable, GOT or some sort of global base.
				addr = mDAG.GetMemBasePlusOffset(mTLI.GetPICJumpTableRelocBase(table, mDAG), addr, loc);
			}
			tmp1 = mTLI.ExpandIndirectJTBranch(loc, ld.GetValue(1), addr, jti, mDAG);
			results.Add(tmp1);
		case ISD.BRCOND:
			tmp1 = node[0];
			tmp2 = node[1];
			if ((tmp2.Opcode == ISD.SETCC) && mTLI.IsOperationLegalOrCustom(ISD.BR_CC, tmp2[0].Type))
				tmp1 = mDAG.GetNode(ISD.BR_CC, loc, MVT.Other, tmp1, tmp2[2], tmp2[0], tmp2[1], node[2]);
			else
			{
				// We test only the i1 bit.  Skip the AND if UNDEF or another AND.
				if (tmp2.IsUndef || ((tmp2.Opcode == ISD.AND) && SDPattern.IsOneConstant(tmp2[1])))
					tmp3 = tmp2;
				else
					tmp3 = mDAG.GetNode(ISD.AND, loc, tmp2.Type, tmp2, mDAG.GetConstant(1, loc, tmp2.Type));
				tmp1 = mDAG.GetNode(ISD.BR_CC, loc, MVT.Other, tmp1, mDAG.GetCondCode(CondCode.SETNE), tmp3, mDAG.GetConstant(0, loc, tmp3.Type), node[2]);
			}
			results.Add(tmp1);
		case ISD.SETCC, ISD.VP_SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			let isVP = node.mOpcode == ISD.VP_SETCC;
			let isStrict = (node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS);
			let isSignaling = node.mOpcode == ISD.STRICT_FSETCCS;
			var chain = isStrict ? node[0] : SDValue();
			int offset = isStrict ? 1 : 0;
			tmp1 = node[0 + offset];
			tmp2 = node[1 + offset];
			tmp3 = node[2 + offset];
			SDValue mask = default;
			SDValue evl = default;
			if (isVP)
			{
				mask = node[3 + offset];
				evl = node[4 + offset];
			}
			let legalized = mTLI.LegalizeSetCCCondCode(mDAG, node.GetType(0), ref tmp1, ref tmp2, ref tmp3, mask, evl, ref needInvert, loc, ref chain, isSignaling);
			if (legalized)
			{
				// If we expanded the SETCC by swapping LHS and RHS, or by inverting the
				// condition code, create a new SETCC node.
				if (tmp3.mNode != null)
				{
					if (isStrict)
					{
						tmp1 = mDAG.GetNode(node.mOpcode, loc, node.mTypes, SDValue[?](chain, tmp1, tmp2, tmp3), node.mFlags);
						chain = tmp1.GetValue(1);
					}
					else if (isVP)
						tmp1 = mDAG.GetNode(node.mOpcode, loc, node.GetType(0), SDValue[?](tmp1, tmp2, tmp3, mask, evl), node.mFlags);
					else
						tmp1 = mDAG.GetNode(node.mOpcode, loc, node.GetType(0), tmp1, tmp2, tmp3, node.mFlags);
				}
				// If we expanded the SETCC by inverting the condition code, then wrap
				// the existing SETCC in a NOT to restore the intended condition.
				if (needInvert)
				{
					if (!isVP)
						tmp1 = mDAG.GetLogicalNot(loc, tmp1, tmp1.mNode.GetType(0));
					else
						tmp1 = mDAG.GetVPLogicalNot(loc, tmp1, mask, evl, tmp1.mNode.GetType(0));
				}
				results.Add(tmp1);
				if (isStrict)
					results.Add(chain);
				break;
			}
			// FIXME: It seems Legalized is false iff CCCode is Legal. I don't
			// understand if this code is useful for strict nodes.
			// Otherwise, SETCC for the given comparison type must be completely
			// illegal; expand it into a SELECT_CC.
			// FIXME: This drops the mask/evl for VP_SETCC.
			let type = node.GetType(0);
			let tmp1VT = tmp1.Type;
			tmp1 = mDAG.GetNode(ISD.SELECT_CC, loc, type, tmp1, tmp2, mDAG.GetBoolConstant(true, loc, type, tmp1VT), mDAG.GetBoolConstant(false, loc, type,
				tmp1VT), tmp3, node.mFlags);
			results.Add(tmp1);
		case ISD.SELECT_CC:
			// TODO: need to add STRICT_SELECT_CC and STRICT_SELECT_CCS
			tmp1 = node[0];
			// LHS
			tmp2 = node[1];
			// RHS
			tmp3 = node[2];
			// True
			tmp4 = node[3];
			// False
			let type = node.GetType(0);
			SDValue chain = default;
			var cc = node[4];
			let ccOp = ((CondCodeSDNode)cc.mNode).mCondition;
			if (mTLI.IsCondCodeLegalOrCustom(ccOp, tmp1.SimpleType))
			{
				// If the condition code is legal, then we need to expand this
				// node using SETCC and SELECT.
				let cmpVT = tmp1.Type;
				let ccvt = GetSetCCResultType(cmpVT);
				let cond = mDAG.GetNode(ISD.SETCC, loc, ccvt, tmp1, tmp2, cc, node.mFlags);
				results.Add(mDAG.GetSelect(loc, type, cond, tmp3, tmp4, node.mFlags));
				break;
			}
			// SELECT_CC is legal, so the condition code must not be.
			var legalized = false;
			// Try to legalize by inverting the condition.  This is for targets that
			// might support an ordered version of a condition, but not the unordered
			// version (or vice versa).
			let invCC = ccOp.GetInverse(tmp1.Type);
			if (mTLI.IsCondCodeLegalOrCustom(invCC, tmp1.SimpleType))
			{
				// Use the new condition code and swap true and false
				legalized = true;
				tmp1 = mDAG.GetSelectCC(loc, tmp1, tmp2, tmp4, tmp3, invCC, node.mFlags);
			}
			else
			{
				// If The inverse is not legal, then try to swap the arguments using
				// the inverse condition code.
				let swapInvCC = invCC.Swapped;
				if (mTLI.IsCondCodeLegalOrCustom(swapInvCC, tmp1.SimpleType))
				{
					// The swapped inverse condition is legal, so swap true and false,
					// lhs and rhs.
					legalized = true;
					tmp1 = mDAG.GetSelectCC(loc, tmp2, tmp1, tmp4, tmp3, swapInvCC, node.mFlags);
				}
			}
			if (!legalized)
			{
				legalized = mTLI.LegalizeSetCCCondCode(mDAG, GetSetCCResultType(tmp1.Type), ref tmp1, ref tmp2, ref cc, SDValue(), SDValue(), ref needInvert, loc,
					ref chain);
				// If we expanded the SETCC by inverting the condition code, then swap
				// the True/False operands to match.
				if (needInvert)
					Swap!(tmp3, tmp4);
				// If we expanded the SETCC by swapping LHS and RHS, or by inverting the
				// condition code, create a new SELECT_CC node.
				if (cc.mNode != null)
					tmp1 = mDAG.GetNode(ISD.SELECT_CC, loc, node.GetType(0), tmp1, tmp2, tmp3, tmp4, cc, node.mFlags);
				else
				{
					tmp2 = mDAG.GetConstant(0, loc, tmp1.Type);
					cc = mDAG.GetCondCode(CondCode.SETNE);
					tmp1 = mDAG.GetNode(ISD.SELECT_CC, loc, node.GetType(0), tmp1, tmp2, tmp3, tmp4, cc, node.mFlags);
				}
			}
			results.Add(tmp1);
		case ISD.BR_CC:
			// TODO: need to add STRICT_BR_CC and STRICT_BR_CCS
			SDValue chain = default;
			tmp1 = node[0];
			// Chain
			tmp2 = node[2];
			// LHS
			tmp3 = node[3];
			// RHS
			tmp4 = node[1];
			// CC
			let legalized = mTLI.LegalizeSetCCCondCode(mDAG, GetSetCCResultType(tmp2.Type), ref tmp2, ref tmp3, ref tmp4, SDValue(), SDValue(), ref needInvert,
				loc, ref chain);
			// If we expanded the SETCC by swapping LHS and RHS, create a new BR_CC
			// node.
			if (tmp4.mNode != null)
				tmp1 = mDAG.GetNode(ISD.BR_CC, loc, node.GetType(0), tmp1, tmp4, tmp2, tmp3, node[4]);
			else
			{
				tmp3 = mDAG.GetConstant(0, loc, tmp2.Type);
				tmp4 = mDAG.GetCondCode(needInvert ? CondCode.SETEQ : CondCode.SETNE);
				tmp1 = mDAG.GetNode(ISD.BR_CC, loc, node.GetType(0), tmp1, tmp4, tmp2, tmp3, node[4]);
			}
			results.Add(tmp1);
		case ISD.BUILD_VECTOR:
			results.Add(ExpandBUILDVECTOR(node));
		case ISD.SPLAT_VECTOR:
			results.Add(ExpandSPLATVECTOR(node));
		case ISD.SRA, ISD.SRL, ISD.SHL:
			// Scalarize vector SRA/SRL/SHL.
			let type = node.GetType(0);
			let numElem = type.Count;
			let scalars = scope List<SDValue>();
			for (int idx < numElem)
			{
				let ex = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type.Scalar, node[0], mDAG.GetVectorIdxConstant((uint64)idx, loc));
				let sh = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type.Scalar, node[1], mDAG.GetVectorIdxConstant((uint64)idx, loc));
				scalars.Add(mDAG.GetNode(node.mOpcode, loc, type.Scalar, ex, sh));
			}
			let result = mDAG.GetBuildVector(node.GetType(0), loc, scalars);
			results.Add(result);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_ADD, ISD.VECREDUCE_MUL, ISD.VECREDUCE_AND, ISD.VECREDUCE_OR, ISD.VECREDUCE_XOR,
			ISD.VECREDUCE_SMAX, ISD.VECREDUCE_SMIN, ISD.VECREDUCE_UMAX, ISD.VECREDUCE_UMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM,
			ISD.VECREDUCE_FMINIMUM:
			results.Add(mTLI.ExpandVecReduce(node, mDAG));
		case ISD.VP_CTTZ_ELTS, ISD.VP_CTTZ_ELTS_ZERO_UNDEF:
			results.Add(mTLI.ExpandVPCTTZElements(node, mDAG));
		case ISD.CLEAR_CACHE:
			results.Add(node[0]);
		case ISD.LRINT, ISD.LLRINT:
			let arg = node[0];
			let argVT = arg.Type;
			let resVT = node.GetType(0);
			SDLoc loc = node;
			let roundNode = mDAG.GetNode(ISD.FRINT, loc, argVT, arg);
			results.Add(mDAG.GetNode(ISD.FP_TO_SINT, loc, resVT, roundNode));
		case ISD.ADDRSPACECAST:
			results.Add(mDAG.UnrollVectorOp(node));
		case ISD.GLOBAL_OFFSET_TABLE, ISD.GlobalAddress, ISD.GlobalTLSAddress, ISD.ExternalSymbol, ISD.ConstantPool, ISD.JumpTable, ISD.INTRINSIC_W_CHAIN,
			ISD.INTRINSIC_WO_CHAIN, ISD.INTRINSIC_VOID:
			return true;
		}
		if (!mTLI.mIsStrictFPEnabled && results.IsEmpty && node.IsStrictFPOpcode)
		{
			// FIXME: We were asked to expand a strict floating-point operation,
			// but there is currently no expansion implemented that would preserve
			// the "strict" properties.  For now, we just fall back to the non-strict
			// version if that is legal on the target.  The actual mutation of the
			// operation will happen in SelectionDAGISel::DoInstructionSelection.
			switch (node.mOpcode)
			{
			case ISD.STRICT_FSUB:
				if (mTLI.GetStrictFPOperationAction(ISD.STRICT_FSUB, node.GetType(0)) == .Legal)
					return true;
				if (mTLI.GetStrictFPOperationAction(ISD.STRICT_FADD, node.GetType(0)) != .Legal)
					break;
				let type = node.GetType(0);
				let flags = node.mFlags;
				let neg = mDAG.GetNode(ISD.FNEG, loc, type, node[2], flags);
				let fadd = mDAG.GetNode(ISD.STRICT_FADD, loc, node.mTypes, SDValue[?](node[0], node[1], neg), flags);
				results.Add(fadd);
				results.Add(fadd.GetValue(1));
			case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.STRICT_LRINT, ISD.STRICT_LLRINT, ISD.STRICT_LROUND, ISD.STRICT_LLROUND:
				if (mTLI.GetStrictFPOperationAction(node.mOpcode, node[1].Type) == .Legal)
					return true;
			default:
				if (mTLI.GetStrictFPOperationAction(node.mOpcode, node.GetType(0)) == .Legal)
					return true;
			}
		}
		// Replace the original node with the legalized result.
		if (results.IsEmpty)
			return false;
		ReplaceNode(node, results);
		return true;
	}

	/// Return if we can use the FAST_* variant of a math libcall for the node.
	/// FIXME: This is just guessing, we probably should have unique specific sets
	/// flags required per libcall.
	static bool CanUseFastMathLibcall(SDNode node)
	{
		// FIXME: Probably should define fast to respect nan/inf and only be
		// approximate functions.
		let flags = node.mFlags;
		return flags.Has(.ApproximateFuncs) && flags.Has(.NoNaNs) && flags.Has(.NoInfs) && flags.Has(.NoSignedZeros);
	}

	void ConvertNodeToLibcall(SDNode node)
	{
		let results = scope List<SDValue>();
		SDLoc loc = node;
		MakeLibCallOptions callOptions = default;
		callOptions.mIsPostTypeLegalization = true;
		// FIXME: Check flags on the node to see if we can use a finite call.
		int32 opc = node.mOpcode;
		switch (opc)
		{
		case ISD.ATOMIC_FENCE:
			// If the target didn't lower this, lower it to '__sync_synchronize()' call
			// FIXME: handle "fence singlethread" more efficiently.
			results.Add(CallWithoutArguments("__sync_synchronize", node[0], loc));
		// By default, atomic intrinsics are marked Legal and lowered. Targets
		// which don't support them directly, however, may want libcalls, in which
		// case they mark them Expand, and we get here.
		case ISD.ATOMIC_SWAP, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_CLR, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR,
			ISD.ATOMIC_LOAD_NAND, ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX, ISD.ATOMIC_CMP_SWAP:
			let type = ((AtomicSDNode)node).mMemoryVT.Simple;
			let order = ((AtomicSDNode)node).mMMO.MergedOrdering;
			var lc = RTLIB.GetOutlineAtomic(opc, order, type);
			let retVT = node.GetType(0);
			let ops = scope List<SDValue>();
			if (mTLI.HasLibcall(lc))
			{
				// If outline atomic available, prepare its arguments and expand.
				ops.AddRange(node.Operands.Skip(2));
				ops.Add(node[1]);
			}
			else
			{
				lc = RTLIB.GetSync(opc, type);
				// Arguments for expansion to sync libcall
				ops.AddRange(node.Operands.Skip(1));
			}
			let tmp = mTLI.MakeLibCall(mDAG, lc, retVT, ops, callOptions, node, node[0]);
			results.Add(tmp.result);
			results.Add(tmp.chain);
		case ISD.TRAP:
			// If this operation is not supported, lower it to 'abort()' call
			results.Add(CallWithoutArguments("abort", node[0], loc));
		case ISD.CLEAR_CACHE:
			let inputChain = node[0];
			let startVal = node[1];
			let endVal = node[2];
			let tmp = mTLI.MakeLibCall(mDAG, RTLIB.CLEAR_CACHE, MVT.isVoid, SDValue[?](startVal, endVal), callOptions, node, inputChain);
			results.Add(tmp.chain);
		case ISD.FMINNUM, ISD.STRICT_FMINNUM:
			ExpandFPLibCall(node, RTLIB.FMIN_F32, RTLIB.FMIN_F64, RTLIB.FMIN_F80, RTLIB.FMIN_F128, RTLIB.FMIN_PPCF128, results);
		// FIXME: We do not have libcalls for FMAXIMUM and FMINIMUM. So, we cannot use
		// libcall legalization for these nodes, but there is no default expasion for
		// these nodes either (see PR63267 for example).
		case ISD.FMAXNUM, ISD.STRICT_FMAXNUM:
			ExpandFPLibCall(node, RTLIB.FMAX_F32, RTLIB.FMAX_F64, RTLIB.FMAX_F80, RTLIB.FMAX_F128, RTLIB.FMAX_PPCF128, results);
		case ISD.FMINIMUMNUM:
			ExpandFPLibCall(node, RTLIB.FMINIMUM_NUM_F32, RTLIB.FMINIMUM_NUM_F64, RTLIB.FMINIMUM_NUM_F80, RTLIB.FMINIMUM_NUM_F128, RTLIB.FMINIMUM_NUM_PPCF128,
				results);
		case ISD.FMAXIMUMNUM:
			ExpandFPLibCall(node, RTLIB.FMAXIMUM_NUM_F32, RTLIB.FMAXIMUM_NUM_F64, RTLIB.FMAXIMUM_NUM_F80, RTLIB.FMAXIMUM_NUM_F128, RTLIB.FMAXIMUM_NUM_PPCF128,
				results);
		case ISD.FSQRT, ISD.STRICT_FSQRT:
			// FIXME: Probably should define fast to respect nan/inf and only be
			// approximate functions.
			ExpandFastFPLibCall(node, CanUseFastMathLibcall(node), (RTLIB.FAST_SQRT_F32, RTLIB.SQRT_F32), (RTLIB.FAST_SQRT_F64, RTLIB.SQRT_F64),
				(RTLIB.FAST_SQRT_F80, RTLIB.SQRT_F80), (RTLIB.FAST_SQRT_F128, RTLIB.SQRT_F128), (RTLIB.FAST_SQRT_PPCF128, RTLIB.SQRT_PPCF128), results);
		case ISD.FCBRT:
			ExpandFPLibCall(node, RTLIB.CBRT_F32, RTLIB.CBRT_F64, RTLIB.CBRT_F80, RTLIB.CBRT_F128, RTLIB.CBRT_PPCF128, results);
		case ISD.FSIN, ISD.STRICT_FSIN:
			ExpandFPLibCall(node, RTLIB.SIN_F32, RTLIB.SIN_F64, RTLIB.SIN_F80, RTLIB.SIN_F128, RTLIB.SIN_PPCF128, results);
		case ISD.FCOS, ISD.STRICT_FCOS:
			ExpandFPLibCall(node, RTLIB.COS_F32, RTLIB.COS_F64, RTLIB.COS_F80, RTLIB.COS_F128, RTLIB.COS_PPCF128, results);
		case ISD.FTAN, ISD.STRICT_FTAN:
			ExpandFPLibCall(node, RTLIB.TAN_F32, RTLIB.TAN_F64, RTLIB.TAN_F80, RTLIB.TAN_F128, RTLIB.TAN_PPCF128, results);
		case ISD.FASIN, ISD.STRICT_FASIN:
			ExpandFPLibCall(node, RTLIB.ASIN_F32, RTLIB.ASIN_F64, RTLIB.ASIN_F80, RTLIB.ASIN_F128, RTLIB.ASIN_PPCF128, results);
		case ISD.FACOS, ISD.STRICT_FACOS:
			ExpandFPLibCall(node, RTLIB.ACOS_F32, RTLIB.ACOS_F64, RTLIB.ACOS_F80, RTLIB.ACOS_F128, RTLIB.ACOS_PPCF128, results);
		case ISD.FATAN, ISD.STRICT_FATAN:
			ExpandFPLibCall(node, RTLIB.ATAN_F32, RTLIB.ATAN_F64, RTLIB.ATAN_F80, RTLIB.ATAN_F128, RTLIB.ATAN_PPCF128, results);
		case ISD.FATAN2, ISD.STRICT_FATAN2:
			ExpandFPLibCall(node, RTLIB.ATAN2_F32, RTLIB.ATAN2_F64, RTLIB.ATAN2_F80, RTLIB.ATAN2_F128, RTLIB.ATAN2_PPCF128, results);
		case ISD.FSINH, ISD.STRICT_FSINH:
			ExpandFPLibCall(node, RTLIB.SINH_F32, RTLIB.SINH_F64, RTLIB.SINH_F80, RTLIB.SINH_F128, RTLIB.SINH_PPCF128, results);
		case ISD.FCOSH, ISD.STRICT_FCOSH:
			ExpandFPLibCall(node, RTLIB.COSH_F32, RTLIB.COSH_F64, RTLIB.COSH_F80, RTLIB.COSH_F128, RTLIB.COSH_PPCF128, results);
		case ISD.FTANH, ISD.STRICT_FTANH:
			ExpandFPLibCall(node, RTLIB.TANH_F32, RTLIB.TANH_F64, RTLIB.TANH_F80, RTLIB.TANH_F128, RTLIB.TANH_PPCF128, results);
		case ISD.FSINCOS, ISD.FSINCOSPI:
			let type = node.GetType(0);
			let lc = (node.mOpcode == ISD.FSINCOS) ? RTLIB.GetFP("SINCOS", type) : RTLIB.GetFP("SINCOSPI", type);
			let expanded = mTLI.ExpandMultipleResultFPLibCall(mDAG, lc, node, results);
			if (!expanded)
			{
				NoLibcall(node);
			}
		case ISD.FLOG, ISD.STRICT_FLOG:
			ExpandFPLibCall(node, RTLIB.LOG_F32, RTLIB.LOG_F64, RTLIB.LOG_F80, RTLIB.LOG_F128, RTLIB.LOG_PPCF128, results);
		case ISD.FLOG2, ISD.STRICT_FLOG2:
			ExpandFPLibCall(node, RTLIB.LOG2_F32, RTLIB.LOG2_F64, RTLIB.LOG2_F80, RTLIB.LOG2_F128, RTLIB.LOG2_PPCF128, results);
		case ISD.FLOG10, ISD.STRICT_FLOG10:
			ExpandFPLibCall(node, RTLIB.LOG10_F32, RTLIB.LOG10_F64, RTLIB.LOG10_F80, RTLIB.LOG10_F128, RTLIB.LOG10_PPCF128, results);
		case ISD.FEXP, ISD.STRICT_FEXP:
			ExpandFPLibCall(node, RTLIB.EXP_F32, RTLIB.EXP_F64, RTLIB.EXP_F80, RTLIB.EXP_F128, RTLIB.EXP_PPCF128, results);
		case ISD.FEXP2, ISD.STRICT_FEXP2:
			ExpandFPLibCall(node, RTLIB.EXP2_F32, RTLIB.EXP2_F64, RTLIB.EXP2_F80, RTLIB.EXP2_F128, RTLIB.EXP2_PPCF128, results);
		case ISD.FEXP10:
			ExpandFPLibCall(node, RTLIB.EXP10_F32, RTLIB.EXP10_F64, RTLIB.EXP10_F80, RTLIB.EXP10_F128, RTLIB.EXP10_PPCF128, results);
		case ISD.FTRUNC, ISD.STRICT_FTRUNC:
			ExpandFPLibCall(node, RTLIB.TRUNC_F32, RTLIB.TRUNC_F64, RTLIB.TRUNC_F80, RTLIB.TRUNC_F128, RTLIB.TRUNC_PPCF128, results);
		case ISD.FFLOOR, ISD.STRICT_FFLOOR:
			ExpandFPLibCall(node, RTLIB.FLOOR_F32, RTLIB.FLOOR_F64, RTLIB.FLOOR_F80, RTLIB.FLOOR_F128, RTLIB.FLOOR_PPCF128, results);
		case ISD.FCEIL, ISD.STRICT_FCEIL:
			ExpandFPLibCall(node, RTLIB.CEIL_F32, RTLIB.CEIL_F64, RTLIB.CEIL_F80, RTLIB.CEIL_F128, RTLIB.CEIL_PPCF128, results);
		case ISD.FRINT, ISD.STRICT_FRINT:
			ExpandFPLibCall(node, RTLIB.RINT_F32, RTLIB.RINT_F64, RTLIB.RINT_F80, RTLIB.RINT_F128, RTLIB.RINT_PPCF128, results);
		case ISD.FNEARBYINT, ISD.STRICT_FNEARBYINT:
			ExpandFPLibCall(node, RTLIB.NEARBYINT_F32, RTLIB.NEARBYINT_F64, RTLIB.NEARBYINT_F80, RTLIB.NEARBYINT_F128, RTLIB.NEARBYINT_PPCF128, results);
		case ISD.FROUND, ISD.STRICT_FROUND:
			ExpandFPLibCall(node, RTLIB.ROUND_F32, RTLIB.ROUND_F64, RTLIB.ROUND_F80, RTLIB.ROUND_F128, RTLIB.ROUND_PPCF128, results);
		case ISD.FROUNDEVEN, ISD.STRICT_FROUNDEVEN:
			ExpandFPLibCall(node, RTLIB.ROUNDEVEN_F32, RTLIB.ROUNDEVEN_F64, RTLIB.ROUNDEVEN_F80, RTLIB.ROUNDEVEN_F128, RTLIB.ROUNDEVEN_PPCF128, results);
		case ISD.FLDEXP, ISD.STRICT_FLDEXP:
			ExpandFPLibCall(node, RTLIB.LDEXP_F32, RTLIB.LDEXP_F64, RTLIB.LDEXP_F80, RTLIB.LDEXP_F128, RTLIB.LDEXP_PPCF128, results);
		case ISD.FMODF, ISD.FFREXP:
			let type = node.GetType(0);
			let lc = (node.mOpcode == ISD.FMODF) ? RTLIB.GetFP("MODF", type) : RTLIB.GetFP("FREXP", type);
			let expanded = mTLI.ExpandMultipleResultFPLibCall(mDAG, lc, node, results, 0);
			if (!expanded)
				Runtime.FatalError("Expected scalar FFREXP/FMODF to expand to libcall!");
		case ISD.FPOWI, ISD.STRICT_FPOWI:
			let lc = RTLIB.GetFP("POWI", node.GetSimpleType(0));
			if (!mTLI.HasLibcall(lc))
			{
				// Some targets don't have a powi libcall; use pow instead.
				if (node.IsStrictFPOpcode)
				{
					let exponent = mDAG.GetNode(ISD.STRICT_SINT_TO_FP, node, mDAG.GetVTList(node.GetType(0), node.GetType(1)), SDValue[?](node[0], node[2]));
					let fpow = mDAG.GetNode(ISD.STRICT_FPOW, node, mDAG.GetVTList(node.GetType(0), node.GetType(1)), SDValue[?](exponent.GetValue(1), node[1], exponent));
					results.Add(fpow);
					results.Add(fpow.GetValue(1));
				}
				else
				{
					let exponent = mDAG.GetNode(ISD.SINT_TO_FP, node, node.GetType(0), node[1]);
					results.Add(mDAG.GetNode(ISD.FPOW, node, node.GetType(0), node[0], exponent));
				}
				break;
			}
			int offset = node.IsStrictFPOpcode ? 1 : 0;
			let exponentHasSizeOfInt = mDAG.mLibInfo.IntSize == node[1 + offset].Type.Bits;
			if (!exponentHasSizeOfInt)
			{
				// If the exponent does not match with sizeof(int) a libcall to
				// RTLIB::POWI would use the wrong type for the argument.
				CodeGenError.Fatal("POWI exponent does not match sizeof(int)");
				results.Add(mDAG.GetPoison(node.GetType(0)));
				break;
			}
			ExpandFPLibCall(node, lc, results);
		case ISD.FPOW, ISD.STRICT_FPOW:
			ExpandFPLibCall(node, RTLIB.POW_F32, RTLIB.POW_F64, RTLIB.POW_F80, RTLIB.POW_F128, RTLIB.POW_PPCF128, results);
		case ISD.LROUND, ISD.STRICT_LROUND:
			ExpandArgFPLibCall(node, RTLIB.LROUND_F32, RTLIB.LROUND_F64, RTLIB.LROUND_F80, RTLIB.LROUND_F128, RTLIB.LROUND_PPCF128, results);
		case ISD.LLROUND, ISD.STRICT_LLROUND:
			ExpandArgFPLibCall(node, RTLIB.LLROUND_F32, RTLIB.LLROUND_F64, RTLIB.LLROUND_F80, RTLIB.LLROUND_F128, RTLIB.LLROUND_PPCF128, results);
		case ISD.LRINT, ISD.STRICT_LRINT:
			ExpandArgFPLibCall(node, RTLIB.LRINT_F32, RTLIB.LRINT_F64, RTLIB.LRINT_F80, RTLIB.LRINT_F128, RTLIB.LRINT_PPCF128, results);
		case ISD.LLRINT, ISD.STRICT_LLRINT:
			ExpandArgFPLibCall(node, RTLIB.LLRINT_F32, RTLIB.LLRINT_F64, RTLIB.LLRINT_F80, RTLIB.LLRINT_F128, RTLIB.LLRINT_PPCF128, results);
		case ISD.FDIV, ISD.STRICT_FDIV:
			ExpandFastFPLibCall(node, CanUseFastMathLibcall(node), (RTLIB.FAST_DIV_F32, RTLIB.DIV_F32), (RTLIB.FAST_DIV_F64, RTLIB.DIV_F64), (RTLIB.FAST_DIV_F80,
				RTLIB.DIV_F80), (RTLIB.FAST_DIV_F128, RTLIB.DIV_F128), (RTLIB.FAST_DIV_PPCF128, RTLIB.DIV_PPCF128), results);
		case ISD.FREM, ISD.STRICT_FREM:
			ExpandFPLibCall(node, RTLIB.REM_F32, RTLIB.REM_F64, RTLIB.REM_F80, RTLIB.REM_F128, RTLIB.REM_PPCF128, results);
		case ISD.FMA, ISD.STRICT_FMA:
			ExpandFPLibCall(node, RTLIB.FMA_F32, RTLIB.FMA_F64, RTLIB.FMA_F80, RTLIB.FMA_F128, RTLIB.FMA_PPCF128, results);
		case ISD.FADD, ISD.STRICT_FADD:
			ExpandFastFPLibCall(node, CanUseFastMathLibcall(node), (RTLIB.FAST_ADD_F32, RTLIB.ADD_F32), (RTLIB.FAST_ADD_F64, RTLIB.ADD_F64), (RTLIB.FAST_ADD_F80,
				RTLIB.ADD_F80), (RTLIB.FAST_ADD_F128, RTLIB.ADD_F128), (RTLIB.FAST_ADD_PPCF128, RTLIB.ADD_PPCF128), results);
		case ISD.FMUL, ISD.STRICT_FMUL:
			ExpandFastFPLibCall(node, CanUseFastMathLibcall(node), (RTLIB.FAST_MUL_F32, RTLIB.MUL_F32), (RTLIB.FAST_MUL_F64, RTLIB.MUL_F64), (RTLIB.FAST_MUL_F80,
				RTLIB.MUL_F80), (RTLIB.FAST_MUL_F128, RTLIB.MUL_F128), (RTLIB.FAST_MUL_PPCF128, RTLIB.MUL_PPCF128), results);
		case ISD.FP16_TO_FP:
			if (node.GetType(0) == MVT.f32)
				results.Add(ExpandLibCall(RTLIB.FPEXT_F16_F32, node, false).0);
		case ISD.STRICT_BF16_TO_FP:
			if (node.GetType(0) == MVT.f32)
			{
				let tmp = mTLI.MakeLibCall(mDAG, RTLIB.FPEXT_BF16_F32, MVT.f32, node[1], callOptions, node, node[0]);
				results.Add(tmp.result);
				results.Add(tmp.chain);
			}
		case ISD.STRICT_FP16_TO_FP:
			if (node.GetType(0) == MVT.f32)
			{
				let tmp = mTLI.MakeLibCall(mDAG, RTLIB.FPEXT_F16_F32, MVT.f32, node[1], callOptions, node, node[0]);
				results.Add(tmp.result);
				results.Add(tmp.chain);
			}
		case ISD.FP_TO_FP16:
			let lc = RTLIB.GetFPRound(node[0].Type, MVT.f16);
			results.Add(ExpandLibCall(lc, node, false).0);
		case ISD.FP_TO_BF16:
			let lc = RTLIB.GetFPRound(node[0].Type, MVT.bf16);
			results.Add(ExpandLibCall(lc, node, false).0);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			// TODO - Common the code with DAGTypeLegalizer::SoftenFloatRes_XINT_TO_FP
			let isStrict = node.IsStrictFPOpcode;
			let signed = (node.mOpcode == ISD.SINT_TO_FP) || (node.mOpcode == ISD.STRICT_SINT_TO_FP);
			let svt = (node[isStrict ? 1 : 0]).Type;
			let rvt = node.GetType(0);
			EVT nvt = default;
			SDLoc loc = node;
			// Even if the input is legal, no libcall may exactly match, eg. we don't
			// have i1 -> fp conversions. So, it needs to be promoted to a larger type,
			// eg: i13 -> fp. Then, look for an appropriate libcall.
			var lc = RTLIB.UNKNOWN_LIBCALL;
			for (int t = (int)MVT.cFirstInteger; (t <= (int)MVT.cLastInteger) && (lc == RTLIB.UNKNOWN_LIBCALL); t++)
			{
				nvt = (MVT)t;
				// The source needs to big enough to hold the operand.
				if (nvt.BitsGE(svt))
					lc = signed ? RTLIB.GetSIntToFP(nvt, rvt) : RTLIB.GetUIntToFP(nvt, rvt);
			}
			let chain = isStrict ? node[0] : SDValue();
			// Sign/zero extend the argument if the libcall takes a larger type.
			let op = mDAG.GetNode(signed ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND, loc, nvt, node[isStrict ? 1 : 0]);
			callOptions.mIsSigned = signed;
			let tmp = mTLI.MakeLibCall(mDAG, lc, rvt, op, callOptions, loc, chain);
			results.Add(tmp.result);
			if (isStrict)
				results.Add(tmp.chain);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT:
			// TODO - Common the code with DAGTypeLegalizer::SoftenFloatOp_FP_TO_XINT.
			let isStrict = node.IsStrictFPOpcode;
			let signed = (node.mOpcode == ISD.FP_TO_SINT) || (node.mOpcode == ISD.STRICT_FP_TO_SINT);
			let op = node[isStrict ? 1 : 0];
			let svt = op.Type;
			let rvt = node.GetType(0);
			EVT nvt = default;
			SDLoc loc = node;
			// Even if the result is legal, no libcall may exactly match, eg. we don't
			// have fp -> i1 conversions. So, it needs to be promoted to a larger type,
			// eg: fp -> i32. Then, look for an appropriate libcall.
			var lc = RTLIB.UNKNOWN_LIBCALL;
			for (int intVT = (int)MVT.cFirstInteger; (intVT <= (int)MVT.cLastInteger) && (lc == RTLIB.UNKNOWN_LIBCALL); intVT++)
			{
				nvt = (MVT)intVT;
				// The type needs to big enough to hold the result.
				if (nvt.BitsGE(rvt))
					lc = signed ? RTLIB.GetFPToSInt(svt, nvt) : RTLIB.GetFPToUInt(svt, nvt);
			}
			let chain = isStrict ? node[0] : SDValue();
			let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, loc, chain);
			// Truncate the result if the libcall returns a larger type.
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, rvt, tmp.result));
			if (isStrict)
				results.Add(tmp.chain);
		case ISD.FP_ROUND, ISD.STRICT_FP_ROUND:
			// X = FP_ROUND(Y, TRUNC)
			// TRUNC is a flag, which is always an integer that is zero or one.
			// If TRUNC is 0, this is a normal rounding, if it is 1, this FP_ROUND
			// is known to not change the value of Y.
			// We can only expand it into libcall if the TRUNC is 0.
			let isStrict = node.IsStrictFPOpcode;
			let op = node[isStrict ? 1 : 0];
			let chain = isStrict ? node[0] : SDValue();
			let type = node.GetType(0);
			let lc = RTLIB.GetFPRound(op.Type, type);
			let tmp = mTLI.MakeLibCall(mDAG, lc, type, op, callOptions, node, chain);
			results.Add(tmp.result);
			if (isStrict)
				results.Add(tmp.chain);
		case ISD.FP_EXTEND:
			results.Add(ExpandLibCall(RTLIB.GetFPExt(node[0].Type, node.GetType(0)), node, false).0);
		case ISD.STRICT_FP_EXTEND, ISD.STRICT_FP_TO_FP16, ISD.STRICT_FP_TO_BF16:
			var lc = RTLIB.UNKNOWN_LIBCALL;
			if (node.mOpcode == ISD.STRICT_FP_TO_FP16)
				lc = RTLIB.GetFPRound(node[1].Type, MVT.f16);
			else if (node.mOpcode == ISD.STRICT_FP_TO_BF16)
				lc = RTLIB.GetFPRound(node[1].Type, MVT.bf16);
			else
				lc = RTLIB.GetFPExt(node[1].Type, node.GetType(0));
			let tmp = mTLI.MakeLibCall(mDAG, lc, node.GetType(0), node[1], callOptions, node, node[0]);
			results.Add(tmp.result);
			results.Add(tmp.chain);
		case ISD.FSUB, ISD.STRICT_FSUB:
			ExpandFastFPLibCall(node, CanUseFastMathLibcall(node), (RTLIB.FAST_SUB_F32, RTLIB.SUB_F32), (RTLIB.FAST_SUB_F64, RTLIB.SUB_F64), (RTLIB.FAST_SUB_F80,
				RTLIB.SUB_F80), (RTLIB.FAST_SUB_F128, RTLIB.SUB_F128), (RTLIB.FAST_SUB_PPCF128, RTLIB.SUB_PPCF128), results);
		case ISD.SREM:
			results.Add(ExpandIntLibCall(node, true, RTLIB.SREM_I8, RTLIB.SREM_I16, RTLIB.SREM_I32, RTLIB.SREM_I64, RTLIB.SREM_I128));
		case ISD.UREM:
			results.Add(ExpandIntLibCall(node, false, RTLIB.UREM_I8, RTLIB.UREM_I16, RTLIB.UREM_I32, RTLIB.UREM_I64, RTLIB.UREM_I128));
		case ISD.SDIV:
			results.Add(ExpandIntLibCall(node, true, RTLIB.SDIV_I8, RTLIB.SDIV_I16, RTLIB.SDIV_I32, RTLIB.SDIV_I64, RTLIB.SDIV_I128));
		case ISD.UDIV:
			results.Add(ExpandIntLibCall(node, false, RTLIB.UDIV_I8, RTLIB.UDIV_I16, RTLIB.UDIV_I32, RTLIB.UDIV_I64, RTLIB.UDIV_I128));
		case ISD.SDIVREM, ISD.UDIVREM:
			ExpandDivRemLibCall(node, results);
		case ISD.MUL:
			results.Add(ExpandIntLibCall(node, false, RTLIB.MUL_I8, RTLIB.MUL_I16, RTLIB.MUL_I32, RTLIB.MUL_I64, RTLIB.MUL_I128));
		case ISD.CTLZ_ZERO_UNDEF:
			results.Add(ExpandBitCountingLibCall(node, RTLIB.CTLZ_I32, RTLIB.CTLZ_I64, RTLIB.CTLZ_I128));
		case ISD.CTPOP:
			results.Add(ExpandBitCountingLibCall(node, RTLIB.CTPOP_I32, RTLIB.CTPOP_I64, RTLIB.CTPOP_I128));
		case ISD.RESET_FPENV:
			// It is legalized to call 'fesetenv(FE_DFL_ENV)'. On most targets
			// FE_DFL_ENV is defined as '((const fenv_t *) -1)' in glibc.
			let ptrTy = mTLI.GetPointerTy(mDAG.mDataLayout);
			let ptr = mDAG.GetAllOnesConstant(loc, ptrTy);
			let chain = node[0];
			results.Add(mDAG.MakeStateFunctionCall(RTLIB.FESETENV, ptr, chain, loc));
		case ISD.GET_FPENV_MEM:
			let chain = node[0];
			let envPtr = node[1];
			results.Add(mDAG.MakeStateFunctionCall(RTLIB.FEGETENV, envPtr, chain, loc));
		case ISD.SET_FPENV_MEM:
			let chain = node[0];
			let envPtr = node[1];
			results.Add(mDAG.MakeStateFunctionCall(RTLIB.FESETENV, envPtr, chain, loc));
		case ISD.GET_FPMODE:
			// Call fegetmode, which saves control modes into a stack slot. Then load
			// the value to return from the stack.
			let modeVT = node.GetType(0);
			let stackPtr = mDAG.CreateStackTemporary(modeVT);
			let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
			let chain = mDAG.MakeStateFunctionCall(RTLIB.FEGETMODE, stackPtr, node[0], loc);
			let ldInst = mDAG.GetLoad(modeVT, loc, chain, stackPtr, MachinePointerInfo.FixedStack(mDAG.mMF, spfi));
			results.Add(ldInst);
			results.Add(ldInst.GetValue(1));
		case ISD.SET_FPMODE:
			// Move control modes to stack slot and then call fesetmode with the pointer
			// to the slot as argument.
			let mode = node[1];
			let modeVT = mode.Type;
			let stackPtr = mDAG.CreateStackTemporary(modeVT);
			let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
			let stInst = mDAG.GetStore(node[0], loc, mode, stackPtr, MachinePointerInfo.FixedStack(mDAG.mMF, spfi));
			results.Add(mDAG.MakeStateFunctionCall(RTLIB.FESETMODE, stackPtr, stInst, loc));
		case ISD.RESET_FPMODE:
			// It is legalized to a call 'fesetmode(FE_DFL_MODE)'. On most targets
			// FE_DFL_MODE is defined as '((const femode_t *) -1)' in glibc. If not, the
			// target must provide custom lowering.
			let ptrTy = mTLI.GetPointerTy(mDAG.mDataLayout);
			let mode = mDAG.GetAllOnesConstant(loc, ptrTy);
			results.Add(mDAG.MakeStateFunctionCall(RTLIB.FESETMODE, mode, node[0], loc));
		}
		// Replace the original node with the legalized result.
		if (!results.IsEmpty)
			ReplaceNode(node, results);
		else
		{
		}
	}

	/// Determine the vector type to use in place of an original scalar element when
	/// promoting equally sized vectors.
	static MVT GetPromotedVectorElementType(TargetLowering tli, MVT eltVT, MVT newEltVT)
	{
		int oldEltsPerNewElt = eltVT.Bits / newEltVT.Bits;
		let midVT = (oldEltsPerNewElt == 1) ? newEltVT : MVT.Vector(newEltVT, oldEltsPerNewElt);
		return midVT;
	}

	void PromoteNode(SDNode node)
	{
		let results = scope List<SDValue>();
		var ovt = node.GetSimpleType(0);
		if ((node.mOpcode == ISD.UINT_TO_FP) || (node.mOpcode == ISD.SINT_TO_FP) || (node.mOpcode == ISD.SETCC) || (node.mOpcode == ISD.EXTRACT_VECTOR_ELT) ||
			(node.mOpcode == ISD.INSERT_VECTOR_ELT) || (node.mOpcode == ISD.VECREDUCE_FMAX) || (node.mOpcode == ISD.VECREDUCE_FMIN) ||
			(node.mOpcode == ISD.VECREDUCE_FMAXIMUM) || (node.mOpcode == ISD.VECREDUCE_FMINIMUM))
			ovt = node[0].SimpleType;
		if ((node.mOpcode == ISD.ATOMIC_STORE) || (node.mOpcode == ISD.STRICT_UINT_TO_FP) || (node.mOpcode == ISD.STRICT_SINT_TO_FP) ||
			(node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS) || (node.mOpcode == ISD.STRICT_LRINT) ||
			(node.mOpcode == ISD.STRICT_LLRINT) || (node.mOpcode == ISD.STRICT_LROUND) || (node.mOpcode == ISD.STRICT_LLROUND) ||
			(node.mOpcode == ISD.VP_REDUCE_FADD) || (node.mOpcode == ISD.VP_REDUCE_FMUL) || (node.mOpcode == ISD.VP_REDUCE_FMAX) ||
			(node.mOpcode == ISD.VP_REDUCE_FMIN) || (node.mOpcode == ISD.VP_REDUCE_FMAXIMUM) || (node.mOpcode == ISD.VP_REDUCE_FMINIMUM) ||
			(node.mOpcode == ISD.VP_REDUCE_SEQ_FADD))
			ovt = node[1].SimpleType;
		if ((node.mOpcode == ISD.BR_CC) || (node.mOpcode == ISD.SELECT_CC))
			ovt = node[2].SimpleType;
		// Preserve fast math flags
		let fastMathFlags = node.mFlags & SDNodeFlags.FastMath;
		scope SDFlagInserter(mDAG, fastMathFlags);
		let nvt = mTLI.GetTypeToPromoteTo(node.mOpcode, ovt);
		SDLoc loc = node;
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue tmp4 = default;
		switch (node.mOpcode)
		{
		case ISD.CTTZ, ISD.CTTZ_ZERO_UNDEF, ISD.CTLZ, ISD.CTPOP:
			// Zero extend the argument unless its cttz, then use any_extend.
			if ((node.mOpcode == ISD.CTTZ) || (node.mOpcode == ISD.CTTZ_ZERO_UNDEF))
				tmp1 = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, node[0]);
			else
				tmp1 = mDAG.GetNode(ISD.ZERO_EXTEND, loc, nvt, node[0]);
			int32 newOpc = node.mOpcode;
			if (newOpc == ISD.CTTZ)
			{
				// The count is the same in the promoted type except if the original
				// value was zero.  This can be handled by setting the bit just off
				// the top of the original type.
				let topBit = APInt.OneBit(nvt.Bits, ovt.Bits);
				tmp1 = mDAG.GetNode(ISD.OR, loc, nvt, tmp1, mDAG.GetConstant(topBit, loc, nvt));
				newOpc = ISD.CTTZ_ZERO_UNDEF;
			}
			// Perform the larger operation. For CTPOP and CTTZ_ZERO_UNDEF, this is
			// already the correct result.
			tmp1 = mDAG.GetNode(newOpc, loc, nvt, tmp1);
			if (newOpc == ISD.CTLZ)
			{
				// Tmp1 = Tmp1 - (sizeinbits(NVT) - sizeinbits(Old VT))
				tmp1 = mDAG.GetNode(ISD.SUB, loc, nvt, tmp1, mDAG.GetConstant((uint64)(nvt.Bits - ovt.Bits), loc, nvt));
			}
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp1, SDNodeFlags.NoWrap));
		case ISD.CTLZ_ZERO_UNDEF:
			// We know that the argument is unlikely to be zero, hence we can take a
			// different approach as compared to ISD::CTLZ
			// Any Extend the argument
			let anyExtendedNode = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, node[0]);
			// Tmp1 = Tmp1 << (sizeinbits(NVT) - sizeinbits(Old VT))
			let shiftConstant = mDAG.GetShiftAmountConstant((uint64)(nvt.Bits - ovt.Bits), nvt, loc);
			let leftShiftResult = mDAG.GetNode(ISD.SHL, loc, nvt, anyExtendedNode, shiftConstant);
			// Perform the larger operation
			let ctlzResult = mDAG.GetNode(node.mOpcode, loc, nvt, leftShiftResult);
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, ctlzResult));
		case ISD.BITREVERSE, ISD.BSWAP:
			int diffBits = nvt.Bits - ovt.Bits;
			tmp1 = mDAG.GetNode(ISD.ZERO_EXTEND, loc, nvt, node[0]);
			tmp1 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1);
			tmp1 = mDAG.GetNode(ISD.SRL, loc, nvt, tmp1, mDAG.GetShiftAmountConstant((uint64)diffBits, nvt, loc));
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp1));
		case ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT, ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT:
			PromoteLegalFPTOINT(node, loc, results);
		case ISD.FP_TO_UINT_SAT, ISD.FP_TO_SINT_SAT:
			results.Add(PromoteLegalFPTOINTSAT(node, loc));
		case ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP:
			PromoteLegalINTTOFP(node, loc, results);
		case ISD.VAARG:
			var chain = node[0];
			// Get the chain.
			let ptr = node[1];
			// Get the pointer.
			int32 truncOp = 0;
			if (ovt.IsVector)
				truncOp = ISD.BITCAST;
			else
				truncOp = ISD.TRUNCATE;
			// Perform the larger operation, then convert back
			tmp1 = mDAG.GetVAArg(nvt, loc, chain, ptr, node[2], (int)node.GetConstantOperand(3));
			chain = tmp1.GetValue(1);
			tmp2 = mDAG.GetNode(truncOp, loc, ovt, tmp1);
			// Modified the chain result - switch anything that used the old chain to
			// use the new one.
			mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 0), tmp2);
			mDAG.ReplaceAllUsesOfValueWith(SDValue(node, 1), chain);
			if (mUpdatedNodes != null)
			{
				mUpdatedNodes.Add(tmp2.mNode);
				mUpdatedNodes.Add(chain.mNode);
			}
			ReplacedNode(node);
		case ISD.MUL, ISD.SDIV, ISD.SREM, ISD.UDIV, ISD.UREM, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX, ISD.AND, ISD.OR, ISD.XOR:
			int32 extOp = 0;
			int32 truncOp = 0;
			if (ovt.IsVector)
			{
				extOp = ISD.BITCAST;
				truncOp = ISD.BITCAST;
			}
			else
			{
				switch (node.mOpcode)
				{
				case ISD.SDIV, ISD.SREM, ISD.SMIN, ISD.SMAX:
					extOp = ISD.SIGN_EXTEND;
				case ISD.UDIV, ISD.UREM:
					extOp = ISD.ZERO_EXTEND;
				case ISD.UMIN, ISD.UMAX:
					if (mTLI.IsSExtCheaperThanZExt(ovt, nvt))
						extOp = ISD.SIGN_EXTEND;
					else
						extOp = ISD.ZERO_EXTEND;
				default:
					extOp = ISD.ANY_EXTEND;
				}
				truncOp = ISD.TRUNCATE;
			}
			// Promote each of the values to the new type.
			tmp1 = mDAG.GetNode(extOp, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(extOp, loc, nvt, node[1]);
			// Perform the larger operation, then convert back
			tmp1 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1, tmp2);
			results.Add(mDAG.GetNode(truncOp, loc, ovt, tmp1));
		case ISD.UMUL_LOHI, ISD.SMUL_LOHI:
			// Promote to a multiply in a wider integer type.
			int32 extOp = (node.mOpcode == ISD.UMUL_LOHI) ? ISD.ZERO_EXTEND : ISD.SIGN_EXTEND;
			tmp1 = mDAG.GetNode(extOp, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(extOp, loc, nvt, node[1]);
			tmp1 = mDAG.GetNode(ISD.MUL, loc, nvt, tmp1, tmp2);
			int originalSize = ovt.ScalarBits;
			tmp2 = mDAG.GetNode(ISD.SRL, loc, nvt, tmp1, mDAG.GetShiftAmountConstant((uint64)originalSize, nvt, loc));
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp1));
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp2));
		case ISD.SELECT:
			int32 extOp = 0;
			int32 truncOp = 0;
			if (node.GetType(0).IsVector || (node.GetType(0).Bits == nvt.Bits))
			{
				extOp = ISD.BITCAST;
				truncOp = ISD.BITCAST;
			}
			else if (node.GetType(0).IsInteger)
			{
				extOp = ISD.ANY_EXTEND;
				truncOp = ISD.TRUNCATE;
			}
			else
			{
				extOp = ISD.FP_EXTEND;
				truncOp = ISD.FP_ROUND;
			}
			tmp1 = node[0];
			// Promote each of the values to the new type.
			tmp2 = mDAG.GetNode(extOp, loc, nvt, node[1]);
			tmp3 = mDAG.GetNode(extOp, loc, nvt, node[2]);
			// Perform the larger operation, then round down.
			tmp1 = mDAG.GetSelect(loc, nvt, tmp1, tmp2, tmp3);
			if (truncOp != ISD.FP_ROUND)
				tmp1 = mDAG.GetNode(truncOp, loc, node.GetType(0), tmp1);
			else
				tmp1 = mDAG.GetNode(truncOp, loc, node.GetType(0), tmp1, mDAG.GetIntPtrConstant(0, loc, true));
			results.Add(tmp1);
		case ISD.VECTOR_SHUFFLE:
			let mask = ((ShuffleVectorSDNode)node).Mask;
			// Cast the two input vectors.
			tmp1 = mDAG.GetNode(ISD.BITCAST, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(ISD.BITCAST, loc, nvt, node[1]);
			// Convert the shuffle mask to the right # elements.
			tmp1 = ShuffleWithNarrowerEltType(nvt, ovt, loc, tmp1, tmp2, mask);
			tmp1 = mDAG.GetNode(ISD.BITCAST, loc, ovt, tmp1);
			results.Add(tmp1);
		case ISD.VECTOR_SPLICE_LEFT, ISD.VECTOR_SPLICE_RIGHT:
			tmp1 = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, node[1]);
			tmp3 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1, tmp2, node[2]);
			results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp3));
		case ISD.SELECT_CC:
			var cond = node[4];
			let ccCode = ((CondCodeSDNode)cond.mNode).mCondition;
			// Type of the comparison operands.
			let cvt = node.GetSimpleType(0);
			int32 extOp = ISD.FP_EXTEND;
			if (nvt.IsInteger)
				extOp = ccCode.IsSignedInt ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			// Promote the comparison operands, if needed.
			if (mTLI.IsCondCodeLegal(ccCode, cvt))
			{
				tmp1 = node[0];
				tmp2 = node[1];
			}
			else
			{
				tmp1 = mDAG.GetNode(extOp, loc, nvt, node[0]);
				tmp2 = mDAG.GetNode(extOp, loc, nvt, node[1]);
			}
			// Cast the true/false operands.
			tmp3 = mDAG.GetNode(extOp, loc, nvt, node[2]);
			tmp4 = mDAG.GetNode(extOp, loc, nvt, node[3]);
			tmp1 = mDAG.GetNode(ISD.SELECT_CC, loc, nvt, SDValue[?](tmp1, tmp2, tmp3, tmp4, cond), node.mFlags);
			// Cast the result back to the original type.
			if (extOp != ISD.FP_EXTEND)
				tmp1 = mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp1);
			else
				tmp1 = mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp1, mDAG.GetIntPtrConstant(0, loc, true));
			results.Add(tmp1);
		case ISD.SETCC, ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS:
			int32 extOp = ISD.FP_EXTEND;
			if (nvt.IsInteger)
			{
				let ccCode = ((CondCodeSDNode)node[2].mNode).mCondition;
				if (ccCode.IsSignedInt || mTLI.IsSExtCheaperThanZExt(node[0].Type, nvt))
					extOp = ISD.SIGN_EXTEND;
				else
					extOp = ISD.ZERO_EXTEND;
			}
			if (node.IsStrictFPOpcode)
			{
				let inChain = node[0];
				tmp1 = mDAG.GetStrictFPExtendOrRound(node[1], inChain, loc, nvt).value;
				tmp2 = mDAG.GetStrictFPExtendOrRound(node[2], inChain, loc, nvt).value;
				let tmpChains = scope List<SDValue>()..Add(tmp1.GetValue(1))..Add(tmp2.GetValue(1));
				let outChain = mDAG.GetTokenFactor(loc, tmpChains);
				let vts = mDAG.GetVTList(node.GetType(0), MVT.Other);
				results.Add(mDAG.GetNode(node.mOpcode, loc, vts, SDValue[?](outChain, tmp1, tmp2, node[3]), node.mFlags));
				results.Add(results.Back.GetValue(1));
				break;
			}
			tmp1 = mDAG.GetNode(extOp, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(extOp, loc, nvt, node[1]);
			results.Add(mDAG.GetNode(ISD.SETCC, loc, node.GetType(0), tmp1, tmp2, node[2], node.mFlags));
		case ISD.BR_CC:
			int32 extOp = ISD.FP_EXTEND;
			if (nvt.IsInteger)
			{
				let ccCode = ((CondCodeSDNode)node[1].mNode).mCondition;
				extOp = ccCode.IsSignedInt ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			}
			tmp1 = mDAG.GetNode(extOp, loc, nvt, node[2]);
			tmp2 = mDAG.GetNode(extOp, loc, nvt, node[3]);
			results.Add(mDAG.GetNode(ISD.BR_CC, loc, node.GetType(0), node[0], node[1], tmp1, tmp2, node[4]));
		case ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM,
			ISD.FPOW, ISD.FATAN2:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[1]);
			tmp3 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1, tmp2);
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp3, mDAG.GetIntPtrConstant(0, loc, true)));
		case ISD.STRICT_FMINIMUM, ISD.STRICT_FMAXIMUM:
			let inChain = node[0];
			let vts = mDAG.GetVTList(nvt, MVT.Other);
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, vts, inChain, node[1]);
			tmp2 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, vts, inChain, node[2]);
			let ops = scope List<SDValue>()..Add(inChain)..Add(tmp1)..Add(tmp2);
			tmp3 = mDAG.GetNode(node.mOpcode, loc, vts, ops, node.mFlags);
			tmp4 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), inChain, tmp3, mDAG.GetIntPtrConstant(0, loc, true));
			results.Add(tmp4);
			results.Add(tmp4.GetValue(1));
		case ISD.STRICT_FADD, ISD.STRICT_FSUB, ISD.STRICT_FMUL, ISD.STRICT_FDIV, ISD.STRICT_FMINNUM, ISD.STRICT_FMAXNUM, ISD.STRICT_FREM, ISD.STRICT_FPOW,
			ISD.STRICT_FATAN2:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[2]));
			tmp3 = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, tmp1.GetValue(1), tmp2.GetValue(1));
			tmp1 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp3, tmp1, tmp2));
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp1);
			results.Add(tmp1.GetValue(1));
		case ISD.FMA:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[1]);
			tmp3 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[2]);
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, mDAG.GetNode(node.mOpcode, loc, nvt, tmp1, tmp2, tmp3), mDAG.GetIntPtrConstant(0, loc, true)));
		case ISD.STRICT_FMA:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[2]));
			tmp3 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[3]));
			tmp4 = mDAG.GetNode(ISD.TokenFactor, loc, MVT.Other, tmp1.GetValue(1), tmp2.GetValue(1), tmp3.GetValue(1));
			tmp4 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp4, tmp1, tmp2, tmp3));
			tmp4 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), SDValue[?](tmp4.GetValue(1), tmp4, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp4);
			results.Add(tmp4.GetValue(1));
		case ISD.FCOPYSIGN, ISD.FLDEXP, ISD.FPOWI:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = node[1];
			tmp3 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1, tmp2);
			// fcopysign doesn't change anything but the sign bit, so
			//   (fp_round (fcopysign (fpext a), b))
			// is as precise as
			//   (fp_round (fpext a))
			// which is a no-op. Mark it as a TRUNCating FP_ROUND.
			let isTrunc = node.mOpcode == ISD.FCOPYSIGN;
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp3, mDAG.GetIntPtrConstant(isTrunc ? 1 : 0, loc, true)));
		case ISD.STRICT_FLDEXP:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = node[2];
			tmp3 = mDAG.GetNode(ISD.STRICT_FLDEXP, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1, tmp2));
			tmp4 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), SDValue[?](tmp3.GetValue(1), tmp3, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp4);
			results.Add(tmp4.GetValue(1));
		case ISD.STRICT_FPOWI:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1, node[2]));
			tmp3 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), SDValue[?](tmp2.GetValue(1), tmp2, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp3);
			results.Add(tmp3.GetValue(1));
		case ISD.FFREXP:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(ISD.FFREXP, loc, mDAG.GetVTList(nvt, node.GetType(1)), tmp1);
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp2, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp2.GetValue(1));
		case ISD.FMODF, ISD.FSINCOS, ISD.FSINCOSPI:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, nvt), tmp1);
			tmp3 = mDAG.GetIntPtrConstant(0, loc, true);
			for (int resNum < node.NumValues)
				results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp2.GetValue(resNum), tmp3));
		case ISD.FFLOOR, ISD.FCEIL, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FTRUNC, ISD.FNEG, ISD.FSQRT, ISD.FSIN, ISD.FCOS, ISD.FTAN,
			ISD.FASIN, ISD.FACOS, ISD.FATAN, ISD.FSINH, ISD.FCOSH, ISD.FTANH, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FABS, ISD.FEXP, ISD.FEXP2, ISD.FEXP10,
			ISD.FCANONICALIZE:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1);
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp2, mDAG.GetIntPtrConstant(0, loc, true)));
		case ISD.STRICT_FFLOOR, ISD.STRICT_FCEIL, ISD.STRICT_FRINT, ISD.STRICT_FNEARBYINT, ISD.STRICT_FROUND, ISD.STRICT_FROUNDEVEN, ISD.STRICT_FTRUNC,
			ISD.STRICT_FSQRT, ISD.STRICT_FSIN, ISD.STRICT_FCOS, ISD.STRICT_FTAN, ISD.STRICT_FASIN, ISD.STRICT_FACOS, ISD.STRICT_FATAN, ISD.STRICT_FSINH,
			ISD.STRICT_FCOSH, ISD.STRICT_FTANH, ISD.STRICT_FLOG, ISD.STRICT_FLOG2, ISD.STRICT_FLOG10, ISD.STRICT_FEXP, ISD.STRICT_FEXP2:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1));
			tmp3 = mDAG.GetNode(ISD.STRICT_FP_ROUND, loc, mDAG.GetVTList(ovt, MVT.Other), SDValue[?](tmp2.GetValue(1), tmp2, mDAG.GetIntPtrConstant(0, loc, true)));
			results.Add(tmp3);
			results.Add(tmp3.GetValue(1));
		case ISD.LLROUND, ISD.LROUND, ISD.LRINT, ISD.LLRINT:
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, node[0]);
			tmp2 = mDAG.GetNode(node.mOpcode, loc, node.GetType(0), tmp1);
			results.Add(tmp2);
		case ISD.STRICT_LLROUND, ISD.STRICT_LROUND, ISD.STRICT_LRINT, ISD.STRICT_LLRINT:
			tmp1 = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](node[0], node[1]));
			tmp2 = mDAG.GetNode(node.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](tmp1.GetValue(1), tmp1));
			results.Add(tmp2);
			results.Add(tmp2.GetValue(1));
		case ISD.BUILD_VECTOR:
			let eltVT = ovt.Scalar;
			let newEltVT = nvt.Scalar;
			// Handle bitcasts to a different vector type with the same total bit size
			// e.g. v2i64 = build_vector i64:x, i64:y => v4i32
			//  =>
			//  v4i32 = concat_vectors (v2i32 (bitcast i64:x)), (v2i32 (bitcast i64:y))
			let midVT = GetPromotedVectorElementType(mTLI, eltVT, newEltVT);
			let newOps = scope List<SDValue>();
			for (let op in node.Operands)
				newOps.Add(mDAG.GetNode(ISD.BITCAST, op, midVT, op));
			SDLoc sl = node;
			let concat = mDAG.GetNode((midVT == newEltVT) ? ISD.BUILD_VECTOR : ISD.CONCAT_VECTORS, sl, nvt, newOps);
			let cvtVec = mDAG.GetNode(ISD.BITCAST, sl, ovt, concat);
			results.Add(cvtVec);
		case ISD.EXTRACT_VECTOR_ELT:
			let eltVT = ovt.Scalar;
			let newEltVT = nvt.Scalar;
			// Handle bitcasts to a different vector type with the same total bit size.
			// e.g. v2i64 = extract_vector_elt x:v2i64, y:i32
			//  =>
			//  v4i32:castx = bitcast x:v2i64
			// i64 = bitcast
			//   (v2i32 build_vector (i32 (extract_vector_elt castx, (2 * y))),
			//                       (i32 (extract_vector_elt castx, (2 * y + 1)))
			let midVT = GetPromotedVectorElementType(mTLI, eltVT, newEltVT);
			let newEltsPerOldElt = midVT.Count;
			let idx = node[1];
			let idxVT = idx.Type;
			SDLoc sl = node;
			let factor = mDAG.GetConstant((uint64)newEltsPerOldElt, sl, idxVT);
			let newBaseIdx = mDAG.GetNode(ISD.MUL, sl, idxVT, idx, factor);
			let castVec = mDAG.GetNode(ISD.BITCAST, sl, nvt, node[0]);
			let newOps = scope List<SDValue>();
			for (int i = 0; i < newEltsPerOldElt; i++)
			{
				let idxOffset = mDAG.GetConstant((uint64)i, sl, idxVT);
				let tmpIdx = mDAG.GetNode(ISD.ADD, sl, idxVT, newBaseIdx, idxOffset);
				let elt = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, sl, newEltVT, castVec, tmpIdx);
				newOps.Add(elt);
			}
			let newVec = mDAG.GetBuildVector(midVT, sl, newOps);
			results.Add(mDAG.GetNode(ISD.BITCAST, sl, eltVT, newVec));
		case ISD.INSERT_VECTOR_ELT:
			let eltVT = ovt.Scalar;
			let newEltVT = nvt.Scalar;
			// Handle bitcasts to a different vector type with the same total bit size
			// e.g. v2i64 = insert_vector_elt x:v2i64, y:i64, z:i32
			//  =>
			//  v4i32:castx = bitcast x:v2i64
			//  v2i32:casty = bitcast y:i64
			// v2i64 = bitcast
			//   (v4i32 insert_vector_elt
			//       (v4i32 insert_vector_elt v4i32:castx,
			//                                (extract_vector_elt casty, 0), 2 * z),
			//        (extract_vector_elt casty, 1), (2 * z + 1))
			let midVT = GetPromotedVectorElementType(mTLI, eltVT, newEltVT);
			let newEltsPerOldElt = midVT.Count;
			let val = node[1];
			let idx = node[2];
			let idxVT = idx.Type;
			SDLoc sl = node;
			let factor = mDAG.GetConstant((uint64)newEltsPerOldElt, SDLoc(), idxVT);
			let newBaseIdx = mDAG.GetNode(ISD.MUL, sl, idxVT, idx, factor);
			let castVec = mDAG.GetNode(ISD.BITCAST, sl, nvt, node[0]);
			let castVal = mDAG.GetNode(ISD.BITCAST, sl, midVT, val);
			var newVec = castVec;
			for (int i = 0; i < newEltsPerOldElt; i++)
			{
				let idxOffset = mDAG.GetConstant((uint64)i, sl, idxVT);
				let inEltIdx = mDAG.GetNode(ISD.ADD, sl, idxVT, newBaseIdx, idxOffset);
				let elt = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, sl, newEltVT, castVal, idxOffset);
				newVec = mDAG.GetNode(ISD.INSERT_VECTOR_ELT, sl, nvt, newVec, elt, inEltIdx);
			}
			results.Add(mDAG.GetNode(ISD.BITCAST, sl, ovt, newVec));
		case ISD.SCALAR_TO_VECTOR:
			let eltVT = ovt.Scalar;
			let newEltVT = nvt.Scalar;
			// Handle bitcasts to different vector type with the same total bit size.
			// e.g. v2i64 = scalar_to_vector x:i64
			//   =>
			//  concat_vectors (v2i32 bitcast x:i64), (v2i32 undef)
			let midVT = GetPromotedVectorElementType(mTLI, eltVT, newEltVT);
			let val = node[0];
			SDLoc sl = node;
			let castVal = mDAG.GetNode(ISD.BITCAST, sl, midVT, val);
			let undef = mDAG.GetUndef(midVT);
			let newElts = scope List<SDValue>();
			newElts.Add(castVal);
			let nElts = ovt.Count;
			for (int i = 1; i != nElts; i++)
				newElts.Add(undef);
			let concat = mDAG.GetNode(ISD.CONCAT_VECTORS, sl, nvt, newElts);
			let cvtVec = mDAG.GetNode(ISD.BITCAST, sl, ovt, concat);
			results.Add(cvtVec);
		case ISD.ATOMIC_SWAP, ISD.ATOMIC_STORE:
			let am = (AtomicSDNode)node;
			SDLoc sl = node;
			let castVal = mDAG.GetNode(ISD.BITCAST, sl, nvt, am.Val);
			var op0 = am.BasePtr;
			var op1 = castVal;
			// ATOMIC_STORE uses a swapped operand order from every other AtomicSDNode,
			// but really it should merge with ISD::STORE.
			if (am.mOpcode == ISD.ATOMIC_STORE)
				Swap!(op0, op1);
			let newAtomic = mDAG.GetAtomic(am.mOpcode, sl, nvt, am.Chain, op0, op1, am.mMMO);
			if (am.mOpcode != ISD.ATOMIC_STORE)
			{
				results.Add(mDAG.GetNode(ISD.BITCAST, sl, ovt, newAtomic));
				results.Add(newAtomic.GetValue(1));
			}
			else
				results.Add(newAtomic);
		case ISD.ATOMIC_LOAD:
			let am = (AtomicSDNode)node;
			SDLoc sl = node;
			let newAtomic = mDAG.GetAtomic(ISD.ATOMIC_LOAD, sl, nvt, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](am.Chain, am.BasePtr), am.mMMO);
			results.Add(mDAG.GetNode(ISD.BITCAST, sl, ovt, newAtomic));
			results.Add(newAtomic.GetValue(1));
		case ISD.SPLAT_VECTOR:
			let scalar = node[0];
			let scalarType = scalar.SimpleType;
			let newScalarType = nvt.Scalar;
			if (scalarType.IsInteger)
			{
				tmp1 = mDAG.GetNode(ISD.ANY_EXTEND, loc, newScalarType, scalar);
				tmp2 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1);
				results.Add(mDAG.GetNode(ISD.TRUNCATE, loc, ovt, tmp2));
				break;
			}
			tmp1 = mDAG.GetNode(ISD.FP_EXTEND, loc, newScalarType, scalar);
			tmp2 = mDAG.GetNode(node.mOpcode, loc, nvt, tmp1);
			results.Add(mDAG.GetNode(ISD.FP_ROUND, loc, ovt, tmp2, mDAG.GetIntPtrConstant(0, loc, true)));
		case ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMINIMUM, ISD.VP_REDUCE_FMAX, ISD.VP_REDUCE_FMIN,
			ISD.VP_REDUCE_FMAXIMUM, ISD.VP_REDUCE_FMINIMUM:
			results.Add(PromoteReduction(node));
		}
		// Replace the original node with the legalized result.
		if (!results.IsEmpty)
			ReplaceNode(node, results);
		else
		{
		}
	}
}

/// Forgets nodes that were deleted, as a new node can get the same address.
class LegalizedNodeListener : DAGUpdateListener
{
	HashSet<SDNode> mLegalizedNodes;

	public this(SelectionDAG dag, HashSet<SDNode> legalizedNodes) : base(dag)
	{
		mLegalizedNodes = legalizedNodes;
	}

	public override void NodeDeleted(SDNode node, SDNode replacement) => mLegalizedNodes.Remove(node);
}

extension SelectionDAG
{
	/// This is the entry point for the file.
	public void Legalize()
	{
		AssignTopologicalOrder();
		let legalizedNodes = scope HashSet<SDNode>();
		scope LegalizedNodeListener(this, legalizedNodes);
		let legalizer = scope SelectionDAGLegalize(this, legalizedNodes);
		// Visit all the nodes. We start in topological order, so that we see
		// nodes with their original operands intact. Legalization can produce
		// new nodes which may themselves need to be legalized. Iterate until all
		// nodes have been legalized.
		while (true)
		{
			var anyLegalized = false;
			// The node behind the next one to visit, null at the end of the list.
			SDNode following = null;
			while (true)
			{
				let node = (following == null) ? LastNode : following.mPrevNode;
				if (node == null)
					break;
				let isDead = node.UseEmpty && (node != Root.mNode);
				if (!isDead && legalizedNodes.Add(node))
				{
					anyLegalized = true;
					legalizer.LegalizeOp(node);
				}
				if (node.UseEmpty && (node != Root.mNode))
				{
					following = node.mNextNode;
					DeleteNode(node);
				}
				else
					following = node;
			}
			if (!anyLegalized)
				break;
		}
		// Remove dead nodes now.
		RemoveDeadNodes();
	}

	/// Transforms a SelectionDAG node and any operands to it into a node that is compatible with the target instruction selector.
	/// Returns whether the node itself was left alone, and gives the nodes that were changed.
	public bool LegalizeOp(SDNode node, SetVector<SDNode> updatedNodes)
	{
		let legalizedNodes = scope HashSet<SDNode>();
		let legalizer = scope SelectionDAGLegalize(this, legalizedNodes, updatedNodes);
		// Directly insert the node in question, and legalize it. This will recurse
		// as needed through operands.
		legalizedNodes.Add(node);
		legalizer.LegalizeOp(node);
		return legalizedNodes.Contains(node);
	}
}
