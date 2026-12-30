// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/MatchContext.h
using System;

namespace BeefLLVM.CodeGen;

/// Lets a combine work on usual nodes and on vector-predicated ones, which have a mask and a length: those match only if they agree with the root in these, and new
/// nodes get them too.
struct MatchContext
{
	readonly SelectionDAG mDAG;
	readonly TargetLowering mTLI;
	readonly SDNode mRoot;
	readonly bool mIsVP;
	readonly SDValue mRootMask;
	readonly SDValue mRootLength;

	public this(SelectionDAG dag, SDNode root, bool isVP)
	{
		mDAG = dag;
		mTLI = dag.mTLI;
		mRoot = root;
		mIsVP = isVP;
		mRootMask = default;
		mRootLength = default;
		if (!isVP)
			return;
		Runtime.Assert(root.IsVPOpcode);
		if (let index = ISD.GetVPMaskIndex(root.mOpcode))
			mRootMask = root[index];
		else if (root.mOpcode == ISD.VP_SELECT)
			mRootMask = dag.GetAllOnesConstant(root, root[0].Type);
		if (let index = ISD.GetVPExplicitVectorLengthIndex(root.mOpcode))
			mRootLength = root[index];
	}

	public int32 RootBaseOpcode => mIsVP ? ISD.GetBaseOpcodeForVP(mRoot.mOpcode).Value : mRoot.mOpcode;

	/// Whether the value is a node that is functionally compatible with the opcode.
	public bool Match(SDValue value, int32 opcode)
	{
		if (!mIsVP || !value.mNode.IsVPOpcode)
			return value.Opcode == opcode;
		let baseOpcode = ISD.GetBaseOpcodeForVP(value.Opcode);
		if (!baseOpcode.HasValue || (baseOpcode.Value != opcode))
			return false;
		// Make sure the mask of OpVal is true mask or is same as Root's.
		if (let index = ISD.GetVPMaskIndex(value.Opcode))
		{
			if ((mRootMask != value[index]) && !SDPattern.IsConstantSplatVectorAllOnes(value[index].mNode))
				return false;
		}
		// Make sure the EVL of OpVal is same as Root's.
		if (let index = ISD.GetVPExplicitVectorLengthIndex(value.Opcode))
			return mRootLength == value[index];
		return true;
	}

	int32 GetOpcode(int32 opcode) => mIsVP ? ISD.GetVPForBaseOpcode(opcode).Value : opcode;

	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDNodeFlags? flags = null) =>
		mIsVP ? mDAG.GetNode(GetOpcode(opcode), loc, type, a, mRootMask, mRootLength, flags) : mDAG.GetNode(opcode, loc, type, a, flags);
	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b, SDNodeFlags? flags = null) =>
		mIsVP ? mDAG.GetNode(GetOpcode(opcode), loc, type, a, b, mRootMask, mRootLength, flags) : mDAG.GetNode(opcode, loc, type, a, b, flags);
	public SDValue GetNode(int32 opcode, SDLoc loc, EVT type, SDValue a, SDValue b, SDValue c, SDNodeFlags? flags = null) =>
		mIsVP ? mDAG.GetNode(GetOpcode(opcode), loc, type, a, b, c, mRootMask, mRootLength, flags) : mDAG.GetNode(opcode, loc, type, a, b, c, flags);

	public bool IsOperationLegal(int32 opcode, EVT type) => mTLI.IsOperationLegal(GetOpcode(opcode), type);
	public bool IsOperationLegalOrCustom(int32 opcode, EVT type, bool legalOnly = false) => mTLI.IsOperationLegalOrCustom(GetOpcode(opcode), type, legalOnly);
	public int GetNumOperands(SDValue value) => (mIsVP && value.mNode.IsVPOpcode) ? value.mNode.NumOperands - 2 : value.mNode.NumOperands;
}
