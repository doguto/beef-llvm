// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (addresses of symbols, constants and jump tables)
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	/// The node that makes an address out of a symbol: relative to RIP or absolute.
	int32 GetGlobalWrapperKind(GlobalValue global, uint16 flags)
	{
		if ((global != null) && global.IsAbsoluteSymbolRef)
			return X86ISD.Wrapper;
		if (mSubtarget.IsPICStyleRIPRel && ((flags == X86II.MO_NO_FLAG) || (flags == X86II.MO_COFFSTUB) || (flags == X86II.MO_DLLIMPORT)))
			return X86ISD.WrapperRIP;
		// These are relative to RIP by definition, also in code that is not.
		return ((flags == X86II.MO_GOTPCREL) || (flags == X86II.MO_GOTPCREL_NORELAX)) ? X86ISD.WrapperRIP : X86ISD.Wrapper;
	}

	SDValue AddPICBase(SDValue address, SDLoc loc, SelectionDAG dag) =>
		dag.GetNode(ISD.ADD, loc, address.Type, dag.GetNode(X86ISD.GlobalBaseReg, .(), address.Type), address);

	public SDValue LowerConstantPool(SDValue op, SelectionDAG dag)
	{
		let node = (ConstantPoolSDNode)op.mNode;
		let flags = mSubtarget.ClassifyLocalReference(null);
		let type = EVT(GetPointerTy(dag.mDataLayout));
		var result = dag.GetTargetConstantPool(node.mValue, type, node.mAlign, node.mOffset, flags);
		result = dag.GetNode(GetGlobalWrapperKind(null, flags), op, type, result);
		return (flags != 0) ? AddPICBase(result, op, dag) : result;
	}

	public SDValue LowerJumpTable(SDValue op, SelectionDAG dag)
	{
		let node = (JumpTableSDNode)op.mNode;
		let flags = mSubtarget.ClassifyLocalReference(null);
		var result = dag.GetTargetJumpTable(node.mIndex, op.Type, flags);
		result = dag.GetNode(GetGlobalWrapperKind(null, flags), op, op.Type, result);
		return (flags != 0) ? AddPICBase(result, op, dag) : result;
	}

	public SDValue LowerBlockAddress(SDValue op, SelectionDAG dag)
	{
		let node = (BlockAddressSDNode)op.mNode;
		let flags = mSubtarget.ClassifyBlockAddressReference();
		var result = dag.GetTargetBlockAddress(node.mAddress, op.Type, node.mOffset, flags);
		result = dag.GetNode(GetGlobalWrapperKind(null, flags), op, op.Type, result);
		return X86II.IsGlobalRelativeToPICBase(flags) ? AddPICBase(result, op, dag) : result;
	}

	public SDValue LowerGlobalAddress(SDValue op, SelectionDAG dag) => LowerGlobalOrExternal(op, dag, false, ?);
	public SDValue LowerExternalSymbol(SDValue op, SelectionDAG dag) => LowerGlobalOrExternal(op, dag, false, ?);

	/// The address of a symbol. A symbol to call may stay a plain operand. isImportCall says that the call goes through the import table.
	SDValue LowerGlobalOrExternal(SDValue op, SelectionDAG dag, bool isForCall, out bool isImportCall)
	{
		isImportCall = false;
		let node = op.mNode as GlobalAddressSDNode;
		let global = node?.mGlobal;
		var offset = (node != null) ? node.mOffset : 0;
		let module = dag.mMF.mSource.mModule;
		let flags = isForCall ? mSubtarget.ClassifyGlobalFunctionReference(global, module) : mSubtarget.ClassifyGlobalReference(global);
		let hasPICReg = X86II.IsGlobalRelativeToPICBase(flags);
		let needsLoad = X86II.IsGlobalStubReference(flags);

		SDLoc loc = op;
		let type = op.Type;
		SDValue result;
		if (global != null)
		{
			// A direct reference can hold the offset.
			int64 folded = 0;
			if ((flags == X86II.MO_NO_FLAG) && (offset >= 0) && X86ISelHelpers.IsOffsetSuitableForCodeModel(offset, mTM.mCodeModel, true))
			{
				folded = offset;
				offset = 0;
			}
			result = dag.GetTargetGlobalAddress(global, loc, type, folded, flags);
		}
		else
			result = dag.GetTargetExternalSymbol(((ExternalSymbolSDNode)op.mNode).mSymbol, type, flags);

		if (isForCall && !needsLoad && !hasPICReg && (offset == 0))
			return result;
		if (isForCall && (flags == X86II.MO_DLLIMPORT) && (module.GetModuleFlag("import-call-optimization") != null))
		{
			isImportCall = true;
			return result;
		}
		result = dag.GetNode(GetGlobalWrapperKind(global, flags), loc, type, result);
		if (hasPICReg)
			result = dag.GetNode(ISD.ADD, loc, type, dag.GetNode(X86ISD.GlobalBaseReg, loc, type), result);
		if (needsLoad)
			result = dag.GetLoad(type, loc, dag.EntryNode, result, MachinePointerInfo.GOT(dag.mMF));
		if (offset != 0)
			result = dag.GetNode(ISD.ADD, loc, type, result, dag.GetSignedConstant(offset, loc, type));
		return result;
	}

	/// The place of the return address, which is only made if something asks for it.
	SDValue GetReturnAddressFrameIndex(SelectionDAG dag)
	{
		let info = (X86MachineFunctionInfo)dag.mMF.mInfo;
		if (info.mReturnAddressIndex == 0)
			info.mReturnAddressIndex = (.)dag.mMF.mFrame.CreateFixedObject(SlotSize, -SlotSize, false);
		return dag.GetFrameIndex(info.mReturnAddressIndex, GetPointerTy(dag.mDataLayout));
	}

	int SlotSize => mSubtarget.Is64Bit ? 8 : 4;

	/// What entries of a jump table with relative addresses are relative to.
	public override SDValue GetPICJumpTableRelocBase(SDValue table, SelectionDAG dag) =>
		// Only 64-bit code has instructions that take the address of the table.
		mSubtarget.Is64Bit ? table : dag.GetNode(X86ISD.GlobalBaseReg, .(), GetPointerTy(dag.mDataLayout));
}
