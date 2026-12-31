// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/TargetLowering.cpp (expansion of loads and stores)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension TargetLowering
{
	/// A vector must always be stored in memory as-is, i.e. without any padding
	/// between the elements, since various code depend on it, e.g. in the
	/// handling of a bitcast of a vector type to int, which may be done with a
	/// vector store followed by an integer load. A vector that does not have
	/// elements that are byte-sized must therefore be stored as an integer
	/// built out of the extracted vector elements.
	/// Load the whole vector and avoid masking off the top bits as it makes
	/// the codegen worse.
	public SDValue ScalarizeVectorStore(StoreSDNode st, SelectionDAG dag)
	{
		SDLoc sl = st;
		let chain = st.Chain;
		let basePtr = st.BasePtr;
		let value = st.Val;
		let stVT = st.mMemoryVT;
		if (stVT.IsScalableVector)
			Runtime.FatalError("Cannot scalarize scalable vector stores");
		// The type of the data we want to save
		let regVT = value.Type;
		let regSclVT = regVT.Scalar;
		// The type of data as saved in memory.
		let memSclVT = stVT.Scalar;
		let numElem = stVT.Count;
		// A vector must always be stored in memory as-is, i.e. without any padding
		// between the elements, since various code depend on it, e.g. in the
		// handling of a bitcast of a vector type to int, which may be done with a
		// vector store followed by an integer load. A vector that does not have
		// elements that are byte-sized must therefore be stored as an integer
		// built out of the extracted vector elements.
		if (!memSclVT.IsByteSized)
		{
			int numBits = stVT.Bits;
			let intVT = EVT.Integer(numBits);
			var currVal = dag.GetConstant(0, sl, intVT);
			for (int idx < numElem)
			{
				let elt = dag.GetExtractVectorElt(sl, regSclVT, value, idx);
				let trunc = dag.GetNode(ISD.TRUNCATE, sl, memSclVT, elt);
				let extElt = dag.GetNode(ISD.ZERO_EXTEND, sl, intVT, trunc);
				int shiftIntoIdx = dag.mDataLayout.mBigEndian ? ((numElem - 1) - idx) : idx;
				let shiftAmount = dag.GetConstant((uint64)(shiftIntoIdx * memSclVT.Bits), sl, intVT);
				let shiftedElt = dag.GetNode(ISD.SHL, sl, intVT, extElt, shiftAmount);
				currVal = dag.GetNode(ISD.OR, sl, intVT, currVal, shiftedElt);
			}
			return dag.GetStore(chain, sl, currVal, basePtr, st.PointerInfo, st.BaseAlign, st.mMMO.mFlags, st.AAInfo);
		}
		// Store Stride in bytes
		int stride = memSclVT.Bits / 8;
		// Extract each of the elements from the original vector and save them into
		// memory individually.
		let stores = scope List<SDValue>();
		for (int idx < numElem)
		{
			let elt = dag.GetExtractVectorElt(sl, regSclVT, value, idx);
			let ptr = dag.GetObjectPtrOffset(sl, basePtr, (uint64)(idx * stride));
			// This scalar TruncStore may be illegal, but we legalize it later.
			let store = dag.GetTruncStore(chain, sl, elt, ptr, st.PointerInfo.WithOffset(idx * stride), memSclVT, st.BaseAlign, st.mMMO.mFlags, st.AAInfo);
			stores.Add(store);
		}
		return dag.GetNode(ISD.TokenFactor, sl, MVT.Other, stores);
	}

	public (SDValue, SDValue) ExpandUnalignedLoad(LoadSDNode ld, SelectionDAG dag)
	{
		let chain = ld.Chain;
		var ptr = ld.BasePtr;
		let type = ld.GetType(0);
		let loadedVT = ld.mMemoryVT;
		SDLoc loc = ld;
		let mf = dag.mMF;
		if (type.IsFloatingPoint || type.IsVector)
		{
			let intVT = EVT.Integer(loadedVT.Bits);
			if (IsTypeLegal(intVT) && IsTypeLegal(loadedVT))
			{
				if (!IsOperationLegalOrCustom(ISD.LOAD, intVT) && loadedVT.IsVector)
				{
					// Scalarize the load and let the individual components be handled.
					return ScalarizeVectorLoad(ld, dag);
				}
				// Expand to a (misaligned) integer load of the same size,
				// then bitconvert to floating point or vector.
				let newLoad = dag.GetLoad(intVT, loc, chain, ptr, ld.mMMO);
				var result = dag.GetNode(ISD.BITCAST, loc, loadedVT, newLoad);
				if (loadedVT != type)
					result = dag.GetNode(type.IsFloatingPoint ? ISD.FP_EXTEND : ISD.ANY_EXTEND, loc, type, result);
				return (result, newLoad.GetValue(1));
			}
			// Copy the value to a (aligned) stack slot using (unaligned) integer
			// loads and stores, then do a (aligned) load from the stack slot.
			let regVT = GetRegisterType(intVT);
			int loadedBytes = loadedVT.StoreSize;
			int regBytes = regVT.Bits / 8;
			int numRegs = ((loadedBytes + regBytes) - 1) / regBytes;
			// Make sure the stack slot is also aligned for the register type.
			let stackBase = dag.CreateStackTemporary(loadedVT, regVT);
			let frameIndex = ((FrameIndexSDNode)stackBase.mNode).mIndex;
			let stores = scope List<SDValue>();
			var stackPtr = stackBase;
			int offset = 0;
			let ptrVT = ptr.Type;
			let stackPtrVT = stackPtr.Type;
			let ptrIncrement = dag.GetConstant((uint64)regBytes, loc, ptrVT);
			let stackPtrIncrement = dag.GetConstant((uint64)regBytes, loc, stackPtrVT);
			// Do all but one copies using the full register width.
			for (int i = 1; i < numRegs; i++)
			{
				// Load one integer register's worth from the original location.
				let load = dag.GetLoad(regVT, loc, chain, ptr, ld.PointerInfo.WithOffset(offset), ld.BaseAlign, ld.mMMO.mFlags, ld.AAInfo);
				// Follow the load with a store to the stack slot.  Remember the store.
				stores.Add(dag.GetStore(load.GetValue(1), loc, load, stackPtr, MachinePointerInfo.FixedStack(mf, frameIndex, offset)));
				// Increment the pointers.
				offset += regBytes;
				ptr = dag.GetObjectPtrOffset(loc, ptr, ptrIncrement);
				stackPtr = dag.GetObjectPtrOffset(loc, stackPtr, stackPtrIncrement);
			}
			// The last copy may be partial.  Do an extending load.
			let memVT = EVT.Integer(8 * (loadedBytes - offset));
			var load = dag.GetExtLoad(LoadExtType.ExtLoad, loc, regVT, chain, ptr, ld.PointerInfo.WithOffset(offset), memVT, ld.BaseAlign, ld.mMMO.mFlags,
				ld.AAInfo);
			// Follow the load with a store to the stack slot.  Remember the store.
			// On big-endian machines this requires a truncating store to ensure
			// that the bits end up in the right place.
			stores.Add(dag.GetTruncStore(load.GetValue(1), loc, load, stackPtr, MachinePointerInfo.FixedStack(mf, frameIndex, offset), memVT));
			// The order of the stores doesn't matter - say it with a TokenFactor.
			var tf = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, stores);
			// Finally, perform the original load only redirected to the stack slot.
			load = dag.GetExtLoad(ld.ExtensionType, loc, type, tf, stackBase, MachinePointerInfo.FixedStack(mf, frameIndex, 0), loadedVT);
			// Callers expect a MERGE_VALUES node.
			return (load, tf);
		}
		// Compute the new VT that is half the size of the old one.  This is an
		// integer MVT.
		int numBits = loadedVT.Bits;
		EVT newLoadedVT = default;
		newLoadedVT = EVT.Integer(numBits / 2);
		numBits >>= 1;
		let alignment = ld.BaseAlign;
		int incrementSize = numBits / 8;
		var hiExtType = ld.ExtensionType;
		// If the original load is NON_EXTLOAD, the hi part load must be ZEXTLOAD.
		if (hiExtType == LoadExtType.NonExtLoad)
			hiExtType = LoadExtType.ZExtLoad;
		// Load the value in two parts
		SDValue lo = default;
		SDValue hi = default;
		if (!dag.mDataLayout.mBigEndian)
		{
			lo = dag.GetExtLoad(LoadExtType.ZExtLoad, loc, type, chain, ptr, ld.PointerInfo, newLoadedVT, alignment, ld.mMMO.mFlags, ld.AAInfo);
			ptr = dag.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
			hi = dag.GetExtLoad(hiExtType, loc, type, chain, ptr, ld.PointerInfo.WithOffset(incrementSize), newLoadedVT, alignment, ld.mMMO.mFlags, ld.AAInfo);
		}
		else
		{
			hi = dag.GetExtLoad(hiExtType, loc, type, chain, ptr, ld.PointerInfo, newLoadedVT, alignment, ld.mMMO.mFlags, ld.AAInfo);
			ptr = dag.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
			lo = dag.GetExtLoad(LoadExtType.ZExtLoad, loc, type, chain, ptr, ld.PointerInfo.WithOffset(incrementSize), newLoadedVT, alignment, ld.mMMO.mFlags,
				ld.AAInfo);
		}
		// aggregate the two parts
		let shiftAmount = dag.GetShiftAmountConstant((uint64)numBits, type, loc);
		var result = dag.GetNode(ISD.SHL, loc, type, hi, shiftAmount);
		result = dag.GetNode(ISD.OR, loc, type, result, lo);
		var tf = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
		return (result, tf);
	}

	public SDValue ExpandUnalignedStore(StoreSDNode st, SelectionDAG dag)
	{
		let chain = st.Chain;
		var ptr = st.BasePtr;
		let val = st.Val;
		let type = val.Type;
		let alignment = st.BaseAlign;
		let mf = dag.mMF;
		let storeMemVT = st.mMemoryVT;
		SDLoc loc = st;
		if (storeMemVT.IsFloatingPoint || storeMemVT.IsVector)
		{
			let intVT = EVT.Integer(type.Bits);
			if (IsTypeLegal(intVT))
			{
				if (!IsOperationLegalOrCustom(ISD.STORE, intVT) && storeMemVT.IsVector)
				{
					// Scalarize the store and let the individual components be handled.
					let result = ScalarizeVectorStore(st, dag);
					return result;
				}
				// Expand to a bitconvert of the value to the integer type of the
				// same size, then a (misaligned) int store.
				// FIXME: Does not handle truncating floating point stores!
				var result = dag.GetNode(ISD.BITCAST, loc, intVT, val);
				result = dag.GetStore(chain, loc, result, ptr, st.PointerInfo, alignment, st.mMMO.mFlags);
				return result;
			}
			// Do a (aligned) store to a stack slot, then copy from the stack slot
			// to the final destination using (unaligned) integer loads and stores.
			let regVT = GetRegisterType(EVT.Integer(storeMemVT.Bits));
			let ptrVT = ptr.Type;
			int storedBytes = storeMemVT.StoreSize;
			int regBytes = regVT.Bits / 8;
			int numRegs = ((storedBytes + regBytes) - 1) / regBytes;
			// Make sure the stack slot is also aligned for the register type.
			var stackPtr = dag.CreateStackTemporary(storeMemVT, regVT);
			let frameIndex = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
			// Perform the original store, only redirected to the stack slot.
			let store = dag.GetTruncStore(chain, loc, val, stackPtr, MachinePointerInfo.FixedStack(mf, frameIndex, 0), storeMemVT);
			let stackPtrVT = stackPtr.Type;
			let ptrIncrement = dag.GetConstant((uint64)regBytes, loc, ptrVT);
			let stackPtrIncrement = dag.GetConstant((uint64)regBytes, loc, stackPtrVT);
			let stores = scope List<SDValue>();
			int offset = 0;
			// Do all but one copies using the full register width.
			for (int i = 1; i < numRegs; i++)
			{
				// Load one integer register's worth from the stack slot.
				let load = dag.GetLoad(regVT, loc, store, stackPtr, MachinePointerInfo.FixedStack(mf, frameIndex, offset));
				// Store it to the final location.  Remember the store.
				stores.Add(dag.GetStore(load.GetValue(1), loc, load, ptr, st.PointerInfo.WithOffset(offset), st.BaseAlign, st.mMMO.mFlags));
				// Increment the pointers.
				offset += regBytes;
				stackPtr = dag.GetObjectPtrOffset(loc, stackPtr, stackPtrIncrement);
				ptr = dag.GetObjectPtrOffset(loc, ptr, ptrIncrement);
			}
			// The last store may be partial.  Do a truncating store.  On big-endian
			// machines this requires an extending load from the stack slot to ensure
			// that the bits are in the right place.
			let loadMemVT = EVT.Integer(8 * (storedBytes - offset));
			// Load from the stack slot.
			let load = dag.GetExtLoad(LoadExtType.ExtLoad, loc, regVT, store, stackPtr, MachinePointerInfo.FixedStack(mf, frameIndex, offset), loadMemVT);
			stores.Add(dag.GetTruncStore(load.GetValue(1), loc, load, ptr, st.PointerInfo.WithOffset(offset), loadMemVT, st.BaseAlign, st.mMMO.mFlags, st.AAInfo));
			// The order of the stores doesn't matter - say it with a TokenFactor.
			let result = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, stores);
			return result;
		}
		// Get the half-size VT
		let newStoredVT = storeMemVT.HalfSizedInteger;
		int numBits = newStoredVT.Bits;
		int incrementSize = numBits / 8;
		// Divide the stored value in two parts.
		let shiftAmount = dag.GetShiftAmountConstant((uint64)numBits, val.Type, loc);
		var lo = val;
		// If Val is a constant, replace the upper bits with 0. The SRL will constant
		// fold and not use the upper bits. A smaller constant may be easier to
		// materialize.
		let c = lo.mNode as ConstantSDNode;
		if ((c != null) && !c.IsOpaque)
			lo = dag.GetNode(ISD.AND, loc, type, lo, dag.GetConstant(APInt.LowBitsSet(type.Bits, numBits), loc, type));
		let hi = dag.GetNode(ISD.SRL, loc, type, val, shiftAmount);
		// Store the two parts
		SDValue store1 = default;
		SDValue store2 = default;
		store1 = dag.GetTruncStore(chain, loc, !dag.mDataLayout.mBigEndian ? lo : hi, ptr, st.PointerInfo, newStoredVT, alignment, st.mMMO.mFlags);
		ptr = dag.GetObjectPtrOffset(loc, ptr, (uint64)incrementSize);
		store2 = dag.GetTruncStore(chain, loc, !dag.mDataLayout.mBigEndian ?
			hi : lo, ptr, st.PointerInfo.WithOffset(incrementSize), newStoredVT, alignment, st.mMMO.mFlags, st.AAInfo);
		let result = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, store1, store2);
		return result;
	}

	public SDValue IncrementMemoryAddress(SDValue addr, SDValue mask, SDLoc loc, EVT dataVT, SelectionDAG dag, bool isCompressedMemory)
	{
		SDValue increment = default;
		let addrVT = addr.Type;
		let maskVT = mask.Type;
		if (isCompressedMemory)
		{
			// Incrementing the pointer according to number of '1's in the mask.
			if (dataVT.IsScalableVector)
			{
				let maskExtVT = maskVT.ChangeElementType(MVT.i32);
				let maskExt = dag.GetNode(ISD.ZERO_EXTEND, loc, maskExtVT, mask);
				increment = dag.GetNode(ISD.VECREDUCE_ADD, loc, MVT.i32, maskExt);
			}
			else
			{
				var maskIntVT = EVT.Integer(maskVT.Bits);
				var maskInIntReg = dag.GetBitcast(maskIntVT, mask);
				if (maskIntVT.Bits < 32)
				{
					maskInIntReg = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, maskInIntReg);
					maskIntVT = MVT.i32;
				}
				increment = dag.GetNode(ISD.CTPOP, loc, maskIntVT, maskInIntReg);
			}
			// Scale is an element size in bytes.
			let scale = dag.GetConstant((uint64)(dataVT.ScalarBits / 8), loc, addrVT);
			increment = dag.GetZExtOrTrunc(increment, loc, addrVT);
			increment = dag.GetNode(ISD.MUL, loc, addrVT, increment, scale);
		}
		else
			increment = dag.GetStoreSize(loc, addrVT, dataVT);
		return dag.GetNode(ISD.ADD, loc, addrVT, addr, increment);
	}

	public static SDValue ClampDynamicVectorIndex(SelectionDAG dag, SDValue idx, EVT vecVT, SDLoc loc, int subEC)
	{
		var idx;
		let nElts = vecVT.Count;
		let numSubElts = subEC;
		let idxVT = idx.Type;
		if (vecVT.IsScalableVector && !false)
		{
			// If this is a constant index and we know the value plus the number of the
			// elements in the subvector minus one is less than the minimum number of
			// elements then it's safe to return Idx.
			if (let idxCst = idx.mNode as ConstantSDNode)
			{
				if ((idxCst.ZExtValue + (uint64)(numSubElts - 1)) < (uint64)nElts)
					return idx;
			}
			let vs = dag.GetVScale(loc, idxVT, APInt(idxVT.Bits, (uint64)nElts));
			int32 subOpcode = (numSubElts <= nElts) ? ISD.SUB : ISD.USUBSAT;
			let sub = dag.GetNode(subOpcode, loc, idxVT, vs, dag.GetConstant((uint64)numSubElts, loc, idxVT));
			return dag.GetNode(ISD.UMIN, loc, idxVT, idx, sub);
		}
		if (MathExtras.IsPowerOf2((uint32)nElts) && (numSubElts == 1))
		{
			let imm = APInt.LowBitsSet(idxVT.Bits, MathExtras.Log2((uint32)nElts));
			return dag.GetNode(ISD.AND, loc, idxVT, idx, dag.GetConstant(imm, loc, idxVT));
		}
		int maxIndex = (numSubElts < nElts) ? (nElts - numSubElts) : 0;
		return dag.GetNode(ISD.UMIN, loc, idxVT, idx, dag.GetConstant((uint64)maxIndex, loc, idxVT));
	}

	public SDValue GetVectorElementPointer(SelectionDAG dag, SDValue vecPtr, EVT vecVT, SDValue index,
		SDNodeFlags ptrArithFlags = default) => GetVectorSubVecPointer(dag, vecPtr, vecVT, EVT.Vector(vecVT.Scalar, 1), index, ptrArithFlags);

	public SDValue GetVectorSubVecPointer(SelectionDAG dag, SDValue vecPtr, EVT vecVT, EVT subVecVT, SDValue index, SDNodeFlags ptrArithFlags = default)
	{
		var index;
		SDLoc loc = index;
		// Make sure the index type is big enough to compute in.
		index = dag.GetZExtOrTrunc(index, loc, vecPtr.Type);
		let eltVT = vecVT.Scalar;
		// Calculate the element offset and add it to the pointer.
		int eltSize = eltVT.Bits / 8;
		// FIXME: should be ABI size.
		index = ClampDynamicVectorIndex(dag, index, vecVT, loc, subVecVT.Count);
		let idxVT = index.Type;
		if (subVecVT.IsScalableVector)
			index = dag.GetNode(ISD.MUL, loc, idxVT, index, dag.GetVScale(loc, idxVT, APInt(idxVT.Bits, 1)));
		index = dag.GetNode(ISD.MUL, loc, idxVT, index, dag.GetConstant((uint64)eltSize, loc, idxVT));
		return dag.GetMemBasePlusOffset(vecPtr, index, loc, ptrArithFlags);
	}

	/// Implementation of Emulated TLS Model
	public virtual SDValue LowerToTLSEmulatedModel(GlobalAddressSDNode ga, SelectionDAG dag)
	{
		// Access to address of TLS varialbe xyz is lowered to a function call:
		//   __emutls_get_address( address of global variable named "__emutls_v.xyz" )
		let ptrVT = GetPointerTy(dag.mDataLayout);
		let voidPtrType = dag.mContext.GetPointer();
		SDLoc loc = ga;
		let args = scope List<ArgListEntry>();
		let gv = (GlobalValue)ga.mGlobal.StripPointerCastsAndAliases();
		let emuTlsVarName = scope $"__emutls_v.{gv.mName}";
		let emuTlsVar = gv.mModule.GetNamed(emuTlsVarName);
		args.Add(.(dag.GetGlobalAddress(emuTlsVar, loc, ptrVT), voidPtrType));
		let emuTlsGetAddr = dag.GetExternalSymbol("__emutls_get_address", ptrVT);
		let cli = scope CallLoweringInfo(dag);
		cli.mLoc = loc;
		cli.mChain = dag.EntryNode;
		cli.mArgs.AddRange(args);
		cli.SetLibCallee(CallingConv.cC, voidPtrType, emuTlsGetAddr);
		let callResult = LowerCallTo(cli);
		// TLSADDR will be codegen'ed as call. Inform MFI that function has calls.
		// At last for X86 targets, maybe good for other targets too?
		let mfi = dag.mMF.mFrame;
		mfi.mAdjustsStack = true;
		// Is this only for X86 target?
		mfi.mHasCalls = true;
		return callResult.result;
	}
}
