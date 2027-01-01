// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/AsmPrinter/DebugHandlerBase.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// Finds the scopes and values of a function, and puts labels at the instructions where they start and end.
abstract class DebugHandlerBase
{
	protected AsmPrinter mPrinter;
	/// Whether the module has compile units.
	protected bool mIsActive;
	/// The instruction that is being emitted.
	protected MachineInstr mCurrentInst;
	protected MDNode mPrevInstLoc;
	/// The label at the current position, or null.
	protected MCSymbol mPrevLabel;
	protected MachineBasicBlock mPrevInstBlock;
	/// The block whose epilogue has been marked.
	protected MachineBasicBlock mEpilogueBlock;
	public LexicalScopes mLexicalScopes = new .() ~ delete _;
	protected DbgValueHistoryMap mHistory = new .() ~ delete _;
	protected InstructionOrdering mOrdering = new .() ~ delete _;
	/// Instructions that need a label; null until it is there.
	Dictionary<MachineInstr, MCSymbol> mLabelsBefore = new .() ~ delete _;
	Dictionary<MachineInstr, MCSymbol> mLabelsAfter = new .() ~ delete _;

	protected this(AsmPrinter printer)
	{
		mPrinter = printer;
	}

	protected abstract void BeginFunctionImpl(MachineFunction func);
	protected abstract void EndFunctionImpl(MachineFunction func);
	protected virtual void SkippedNonDebugFunction()
	{
	}

	public virtual void BeginModule(Module module)
	{
		let units = mPrinter.GetNamedMetadata("llvm.dbg.cu");
		mIsActive = (units != null) && !units.mOperands.IsEmpty;
		if (mIsActive)
			mLexicalScopes.Initialize(module);
	}

	protected void RequestLabelBeforeInsn(MachineInstr inst) => mLabelsBefore.TryAdd(inst, null);
	protected void RequestLabelAfterInsn(MachineInstr inst) => mLabelsAfter.TryAdd(inst, null);

	public MCSymbol GetLabelBeforeInsn(MachineInstr inst)
	{
		if (!mLabelsBefore.TryGetValue(inst, let label) || (label == null))
			Runtime.FatalError("there is no label in front of an instruction that debug information refers to");
		return label;
	}

	/// Null if there is none.
	public MCSymbol GetLabelAfterInsn(MachineInstr inst) => mLabelsAfter.TryGetValue(inst, let label) ? label : null;

	void IdentifyScopeMarkers()
	{
		let work = scope List<LexicalScope>();
		work.Add(mLexicalScopes.mFunctionScope);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			work.AddRange(current.mChildren);
			if (current.mIsAbstract)
				continue;
			for (let range in current.mRanges)
			{
				RequestLabelBeforeInsn(range.mFirst);
				RequestLabelAfterInsn(range.mLast);
			}
		}
	}

	/// The size in bits of what a member or a typedef is made of.
	public static uint64 GetBaseTypeSize(MDNode type)
	{
		switch (type.Tag)
		{
		case Dwarf.DW_TAG_member, Dwarf.DW_TAG_typedef, Dwarf.DW_TAG_const_type, Dwarf.DW_TAG_volatile_type, Dwarf.DW_TAG_restrict_type,
			Dwarf.DW_TAG_atomic_type, Dwarf.DW_TAG_immutable_type, Dwarf.DW_TAG_template_alias:
		default: return type.SizeInBits;
		}
		let underlying = type.BaseType;
		if (underlying == null)
			return 0;
		let tag = underlying.Tag;
		if ((tag == Dwarf.DW_TAG_reference_type) || (tag == Dwarf.DW_TAG_rvalue_reference_type))
			return type.SizeInBits;
		return GetBaseTypeSize(underlying);
	}

	/// Whether constants of a type are not sign-extended.
	public static bool IsUnsignedDIType(MDNode declaredType)
	{
		var type = declaredType;
		while (true)
		{
			if (type == null)
				return false;
			if (type.Is("DIStringType"))
				return true;
			let tag = type.Tag;
			if (type.Is("DICompositeType"))
			{
				if (tag != Dwarf.DW_TAG_enumeration_type)
					return true;
			}
			else if (type.Is("DIDerivedType"))
			{
				if ((tag == Dwarf.DW_TAG_pointer_type) || (tag == Dwarf.DW_TAG_ptr_to_member_type) || (tag == Dwarf.DW_TAG_reference_type) ||
					(tag == Dwarf.DW_TAG_rvalue_reference_type))
					return true;
			}
			else if (!type.Is("DISubrangeType"))
			{
				if (tag == Dwarf.DW_TAG_unspecified_type)
					return true;
				switch (type.GetUInt("encoding"))
				{
				case Dwarf.DW_ATE_unsigned, Dwarf.DW_ATE_unsigned_char, Dwarf.DW_ATE_UTF, Dwarf.DW_ATE_boolean, Dwarf.DW_ATE_unsigned_fixed:
					return true;
				default: return false;
				}
			}
			type = type.BaseType;
		}
	}

	public static bool HasDebugInfo(MachineFunction func)
	{
		let subprogram = func.mSource.Subprogram;
		return (subprogram != null) && (subprogram.GetNode("unit").GetUInt("emissionKind") != 0);
	}

	static bool IsDescribedByRegister(MachineInstr inst)
	{
		let (first, end) = inst.DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (inst[i].IsReg && inst[i].Reg.IsValid)
				return true;
		}
		return false;
	}

	public void BeginFunction(MachineFunction func)
	{
		mPrevInstBlock = null;
		mEpilogueBlock = null;
		if (!mIsActive || !HasDebugInfo(func))
		{
			SkippedNonDebugFunction();
			return;
		}
		mLexicalScopes.ScanFunction(func);
		if (mLexicalScopes.IsEmpty)
		{
			BeginFunctionImpl(func);
			return;
		}
		IdentifyScopeMarkers();
		mHistory.Calculate(func);
		mOrdering.Initialize(func);
		mHistory.TrimLocationRanges(mLexicalScopes, mOrdering);
		for (let variable in mHistory.mVariables)
			RequestLabels(variable, func);
		for (let label in mHistory.mLabels)
			RequestLabelBeforeInsn(label.mInst);
		mPrevInstLoc = null;
		mPrevLabel = mPrinter.mFunctionBegin;
		BeginFunctionImpl(func);
	}

	void RequestLabels(DbgValueHistoryMap.Variable variable, MachineFunction func)
	{
		let entries = variable.mEntries;
		if (entries.IsEmpty)
			return;
		let node = variable.mEntity.mNode;
		if ((node.GetUInt("arg") != 0) && (node.ScopeNode.Subprogram == func.mSource.Subprogram))
		{
			// Arguments have their value from the start of the function on, unless it is in a register that is set later.
			let first = entries[0].mInst;
			if (!IsDescribedByRegister(first))
				mLabelsBefore[first] = mPrinter.mFunctionBegin;
			if (DIExpr.IsFragment((MDNode)first.DebugExpression.Metadata))
			{
				FragmentLoop: for (int i < entries.Count)
				{
					if (!entries[i].IsDbgValue)
						continue;
					let expression = (MDNode)entries[i].mInst.DebugExpression.Metadata;
					for (int j < i)
					{
						if (entries[j].IsDbgValue && DIExpr.FragmentsOverlap(expression, (MDNode)entries[j].mInst.DebugExpression.Metadata))
							break FragmentLoop;
					}
					if (IsDescribedByRegister(entries[i].mInst))
						break;
					mLabelsBefore[entries[i].mInst] = mPrinter.mFunctionBegin;
				}
			}
		}
		for (let entry in entries)
		{
			if (entry.IsDbgValue)
				RequestLabelBeforeInsn(entry.mInst);
			else
				RequestLabelAfterInsn(entry.mInst);
		}
	}

	public void BeginBlockSection(MachineBasicBlock block)
	{
		mEpilogueBlock = null;
		if (!block.IsEntry)
			mPrevLabel = block.Symbol;
	}

	public void EndBlockSection()
	{
		mPrevLabel = null;
	}

	void EmitLabelHere()
	{
		if (mPrevLabel != null)
			return;
		mPrevLabel = mPrinter.mContext.CreateTempSymbol("tmp");
		mPrinter.mStreamer.EmitLabel(mPrevLabel);
	}

	public virtual void BeginInstruction(MachineInstr inst)
	{
		if (!mIsActive)
			return;
		mCurrentInst = inst;
		if (!mLabelsBefore.TryGetValue(inst, let label) || (label != null))
			return;
		EmitLabelHere();
		mLabelsBefore[inst] = mPrevLabel;
	}

	public virtual void EndInstruction()
	{
		if (!mIsActive)
			return;
		let inst = mCurrentInst;
		mCurrentInst = null;
		if (!inst.IsMetaInstruction)
		{
			mPrevLabel = null;
			mPrevInstBlock = inst.mParent;
		}
		if (!mLabelsAfter.TryGetValue(inst, let label) || (label != null))
			return;
		// With basic block sections, just use the end symbol of the section if this is the last instruction of the section. This reduces the need for an
		// additional label and also helps merging ranges.
		if (inst.mParent.mIsEndSection && (inst.NextBundle == null))
			mPrevLabel = inst.mParent.EndSymbol;
		EmitLabelHere();
		mLabelsAfter[inst] = mPrevLabel;
	}

	public void EndFunction(MachineFunction func)
	{
		if (mIsActive && HasDebugInfo(func))
			EndFunctionImpl(func);
		mHistory.Clear();
		mLabelsBefore.Clear();
		mLabelsAfter.Clear();
		mOrdering.Clear();
	}
}
