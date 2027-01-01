// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.{h,cpp} (RegsForValue)
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The registers that hold a value, which may need several or hold several values itself.
class RegsForValue
{
	/// Types of the parts of the value, not always legal.
	public List<EVT> mValueVTs = new .() ~ delete _;
	/// For every value the type of its registers and how many there are.
	public List<MVT> mRegisterVTs = new .() ~ delete _;
	public List<int> mCounts = new .() ~ delete _;
	public List<Register> mRegisters = new .() ~ delete _;
	/// Set if the registers follow a calling convention.
	public uint32? mConvention;

	public this()
	{
	}

	public this(Register register, MVT registerVT, EVT valueVT)
	{
		mValueVTs.Add(valueVT);
		mRegisterVTs.Add(registerVT);
		mCounts.Add(1);
		mRegisters.Add(register);
	}

	/// For registers with consecutive numbers.
	public this(TargetLowering lowering, DataLayout layout, Register register, IRType type, uint32? convention)
	{
		mConvention = convention;
		CodeGenAnalysis.ComputeValueVTs(lowering, layout, type, mValueVTs);
		var next = register.mID;
		for (let valueVT in mValueVTs)
		{
			let count = convention.HasValue ? lowering.GetNumRegistersForCallingConv(convention.Value, valueVT) : lowering.GetNumRegisters(valueVT);
			for (int i < count)
				mRegisters.Add(.(next++));
			mRegisterVTs.Add(convention.HasValue ? lowering.GetRegisterTypeForCallingConv(convention.Value, valueVT) : lowering.GetRegisterType(valueVT));
			mCounts.Add(count);
		}
	}

	/// The registers with their sizes in bits.
	public void GetRegsAndSizes(TargetLowering lowering, List<(Register register, uint64 size)> result)
	{
		int next = 0;
		for (int i < mCounts.Count)
		{
			let size = (uint64)RegisterVT(lowering, i).Bits;
			for (int j < mCounts[i])
				result.Add((mRegisters[next++], size));
		}
	}

	public bool IsEmpty => mRegisters.IsEmpty;

	public void Clear()
	{
		mValueVTs.Clear();
		mRegisterVTs.Clear();
		mCounts.Clear();
		mRegisters.Clear();
		mConvention = null;
	}

	public void Append(RegsForValue other)
	{
		mValueVTs.AddRange(other.mValueVTs);
		mRegisterVTs.AddRange(other.mRegisterVTs);
		mCounts.AddRange(other.mCounts);
		mRegisters.AddRange(other.mRegisters);
	}

	MVT RegisterVT(TargetLowering lowering, int index) => mConvention.HasValue ?
		lowering.GetRegisterTypeForCallingConv(mConvention.Value, mRegisterVTs[index]) : mRegisterVTs[index];

	/// Copies out of the registers and assembles the values. The glue is null if the copies need none.
	public SDValue GetCopyFromRegs(SelectionDAG dag, FunctionLoweringInfo funcInfo, SDLoc loc, ref SDValue chain, SDValue* glue, Value value = null)
	{
		if (mValueVTs.IsEmpty)
			return default;
		let values = scope List<SDValue>(mValueVTs.Count);
		let parts = scope List<SDValue>();
		int first = 0;
		for (int index < mValueVTs.Count)
		{
			let registerVT = RegisterVT(dag.mTLI, index);
			parts.Clear();
			for (int i < mCounts[index])
			{
				let register = mRegisters[first + i];
				SDValue part;
				if (glue == null)
					part = dag.GetCopyFromReg(chain, loc, register, registerVT);
				else
				{
					part = dag.GetCopyFromReg(chain, loc, register, registerVT, *glue);
					*glue = part.GetValue(2);
				}
				chain = part.GetValue(1);
				parts.Add(AddAssertion(dag, funcInfo, loc, register, registerVT, part));
			}
			values.Add(dag.GetCopyFromParts(loc, parts, registerVT, mValueVTs[index], value, chain, mConvention));
			first += mCounts[index];
		}
		return dag.GetNode(ISD.MERGE_VALUES, loc, dag.GetVTList((Span<EVT>)mValueVTs), values);
	}

	/// Says in the graph what is known about a virtual register from the blocks that write it.
	static SDValue AddAssertion(SelectionDAG dag, FunctionLoweringInfo funcInfo, SDLoc loc, Register register, MVT registerVT, SDValue part)
	{
		if (!register.IsVirtual || !EVT(registerVT).IsInteger)
			return part;
		let info = funcInfo.GetLiveOutRegInfo(register);
		if (info == null)
			return part;
		let bits = EVT(registerVT).ScalarBits;
		let zeroBits = info.mKnown.CountMinLeadingZeros;
		if (zeroBits == bits)
			return dag.GetConstant(0, loc, registerVT);
		// More is known than one node can say. Take the tightest.
		if (zeroBits > 0)
			return dag.GetNode(ISD.AssertZext, loc, registerVT, part, dag.GetValueType(EVT.Integer(bits - zeroBits)));
		if (info.mNumSignBits > 1)
			return dag.GetNode(ISD.AssertSext, loc, registerVT, part, dag.GetValueType(EVT.Integer(bits - info.mNumSignBits + 1)));
		return part;
	}

	/// Splits a value into the registers. The glue is null if the copies need none.
	public void GetCopyToRegs(SDValue value, SelectionDAG dag, SDLoc loc, ref SDValue chain, SDValue* glue, Value inst = null, int32 preferredExtendType = ISD.ANY_EXTEND)
	{
		var extendKind = preferredExtendType;
		let count = mRegisters.Count;
		let parts = scope List<SDValue>();
		parts.Resize(count);
		int first = 0;
		for (int index < mValueVTs.Count)
		{
			let registerVT = RegisterVT(dag.mTLI, index);
			if ((extendKind == ISD.ANY_EXTEND) && dag.mTLI.IsZExtFree(value, registerVT))
				extendKind = ISD.ZERO_EXTEND;
			dag.GetCopyToParts(loc, .(value.mNode, value.mResNo + (.)index), ((Span<SDValue>)parts).Slice(first, mCounts[index]), registerVT, inst, mConvention, extendKind);
			first += mCounts[index];
		}
		let chains = scope List<SDValue>(count);
		for (int i < count)
		{
			SDValue part;
			if (glue == null)
				part = dag.GetCopyToReg(chain, loc, mRegisters[i], parts[i]);
			else
			{
				part = dag.GetCopyToReg(chain, loc, mRegisters[i], parts[i], *glue);
				*glue = part.GetValue(1);
			}
			chains.Add(part.GetValue(0));
		}
		// With glue, every copy uses the chain of the one before anyway.
		chain = ((count == 1) || (glue != null)) ? chains.Back : dag.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
	}

	/// Appends the flag word and the registers as operands of inline assembly.
	public void AddInlineAsmOperands(InlineAsmFlag.Kind kind, int matchingIndex, SDLoc loc, SelectionDAG dag, List<SDValue> ops)
	{
		var flag = InlineAsmFlag(kind, mRegisters.Count);
		if (matchingIndex >= 0)
			flag.MatchedGroup = matchingIndex;
		else if (!mRegisters.IsEmpty && mRegisters[0].IsVirtual)
			flag.RegClass = dag.mMF.GetClass(mRegisters[0]).mID;
		ops.Add(dag.GetTargetConstant(flag.mBits, loc, .i32));
		if (kind == .Clobber)
		{
			// One register for each, possibly with an illegal type.
			for (int i < mValueVTs.Count)
				ops.Add(dag.GetRegister(mRegisters[i], mRegisterVTs[i]));
			return;
		}
		int next = 0;
		for (int index < mValueVTs.Count)
		{
			for (int i < dag.mTLI.GetNumRegistersIn(mValueVTs[index], mRegisterVTs[index]))
				ops.Add(dag.GetRegister(mRegisters[next++], mRegisterVTs[index]));
		}
	}
}
