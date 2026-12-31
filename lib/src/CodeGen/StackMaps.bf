// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/StackMaps.h and llvm/lib/CodeGen/StackMaps.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// The operands of a STACKMAP: <id>, <numShadowBytes>, live values...
static class StackMapOpers
{
	public const int cID = 0;
	public const int cShadowBytes = 1;
	public const int cVariables = 2;
}

/// The operands of a PATCHPOINT: [<def>], <id>, <numBytes>, <target>, <numArgs>, <cc>, arguments, live values...
struct PatchPointOpers
{
	public const int cID = 0;
	public const int cBytes = 1;
	public const int cTarget = 2;
	public const int cArgCount = 3;
	public const int cCallConv = 4;
	public const int cMetaEnd = 5;

	readonly MachineInstr mInst;
	public readonly bool mHasDef;

	public this(MachineInstr inst)
	{
		mInst = inst;
		mHasDef = inst[0].IsReg && inst[0].IsDef && !inst[0].IsImplicit;
	}

	int Meta(int position = 0) => (mHasDef ? 1 : 0) + position;

	public bool IsAnyReg => CallConv == (int64)CallingConv.cAnyReg;
	public uint64 ID => (.)mInst[Meta(cID)].Imm;
	public int NumPatchBytes => (int)(uint32)mInst[Meta(cBytes)].Imm;
	public ref MachineOperand Target => ref mInst[Meta(cTarget)];
	public int64 CallConv => mInst[Meta(cCallConv)].Imm;
	public int ArgIndex => Meta(cMetaEnd);
	public int NumCallArgs => (int)mInst[Meta(cArgCount)].Imm;
	/// The operand index where the variable list starts.
	public int VariableIndex => ArgIndex + NumCallArgs;
	/// With anyregcc, the arguments are recorded too.
	public int StackMapStart => IsAnyReg ? ArgIndex : VariableIndex;

	/// The implicit operand with a register for the address of the target.
	public int ScratchIndex
	{
		get
		{
			for (int i = VariableIndex; i < mInst.NumOperands; i++)
			{
				if (mInst[i].IsReg && mInst[i].IsDef && mInst[i].IsImplicit && mInst[i].IsEarlyClobber)
					return i;
			}
			Runtime.FatalError("No scratch register available");
		}
	}
}

/// The operands of a STATEPOINT:
/// [<defs>...], <id>, <num patch bytes>, <num call arguments>, <call target>, [call arguments...],
/// <StackMaps::ConstantOp>, <calling convention>, <StackMaps::ConstantOp>, <statepoint flags>, <StackMaps::ConstantOp>, <num deopt args>, [deopt args...],
/// <StackMaps::ConstantOp>, <num gc pointer args>, [gc pointer args...], <StackMaps::ConstantOp>, <num gc allocas>, [gc allocas args...],
/// <StackMaps::ConstantOp>, <num entries in gc map>, [base/derived pairs]
struct StatepointOpers
{
	const int cMetaEnd = 4;

	readonly MachineInstr mInst;
	readonly int mNumDefs;

	public this(MachineInstr inst)
	{
		mInst = inst;
		mNumDefs = inst.NumExplicitDefs;
	}

	public int IDIndex => mNumDefs;
	public int PatchBytesIndex => mNumDefs + 1;
	public int CallArgCountIndex => mNumDefs + 2;
	/// Where the variable operands begin.
	public int VariableIndex => (int)mInst[CallArgCountIndex].Imm + cMetaEnd + mNumDefs;
	public int CallConvIndex => VariableIndex + 1;
	public int FlagsIndex => VariableIndex + 3;
	public int DeoptCountIndex => VariableIndex + 5;

	public uint64 ID => (.)mInst[IDIndex].Imm;
	public int NumPatchBytes => (int)(uint32)mInst[PatchBytesIndex].Imm;
	public ref MachineOperand Target => ref mInst[mNumDefs + 3];
	public uint32 CallConv => (.)mInst[CallConvIndex].Imm;
	public uint64 Flags => (.)mInst[FlagsIndex].Imm;

	/// The index of the next count after a list with its count.
	int SkipList(int countIndex)
	{
		var index = countIndex + 1;
		for (int64 i < mInst[countIndex].Imm)
			index = StackMaps.GetNextMetaArg(mInst, index);
		// Skip <StackMaps::ConstantOp>.
		return index + 1;
	}

	public int GCPointerCountIndex => SkipList(DeoptCountIndex);
	public int AllocaCountIndex => SkipList(GCPointerCountIndex);
	public int GCMapCountIndex => SkipList(AllocaCountIndex);

	/// The index of the first pointer for the garbage collector, or -1.
	public int FirstGCPointer
	{
		get
		{
			let count = GCPointerCountIndex;
			return (mInst[count].Imm == 0) ? -1 : count + 1;
		}
	}

	/// The pairs of places in the list of pointers of the base and of the derived pointer.
	public void GetGCPointerMap(List<(int base_, int derived)> map)
	{
		var index = GCMapCountIndex;
		let count = mInst[index++].Imm;
		for (int64 i < count)
		{
			map.Add(((int)mInst[index].Imm, (int)mInst[index + 1].Imm));
			index += 2;
		}
	}

	/// Whether the register is only used where a stack slot would do as well.
	public bool IsFoldable(Register register)
	{
		let start = VariableIndex;
		for (int i = mNumDefs; i < start; i++)
		{
			if (mInst[i].IsReg && (mInst[i].Reg == register))
				return false;
		}
		return true;
	}

	public static bool IsFoldable(MachineInstr inst, Register register) =>
		(inst.Opcode == TargetOpcode.STATEPOINT) && StatepointOpers(inst).IsFoldable(register);
}

/// Collects where values are at calls, for the runtime of a language, and writes it to a section of its own.
class StackMaps
{
	/// The markers before operands that are not in registers.
	public const int cDirectMemRefOp = 0;
	public const int cIndirectMemRefOp = 1;
	public const int cConstantOp = 2;
	const int cVersion = 3;

	enum LocationType : uint8
	{
		case Unprocessed, Register, Direct, Indirect, Constant, ConstantIndex;
	}

	struct Location : this(LocationType mType, int mSize, int mRegister, int64 mOffset)
	{
	}

	struct LiveOut : this(MCRegister mRegister, int mDwarfNumber, int mSize)
	{
	}

	class CallSite
	{
		public MCExpr mOffset;
		public uint64 mID;
		public List<Location> mLocations = new .() ~ delete _;
		public List<LiveOut> mLiveOuts = new .() ~ delete _;
	}

	readonly AsmPrinter mPrinter;
	List<CallSite> mCallSites = new .() ~ DeleteContainerAndItems!(_);
	List<uint64> mConstants = new .() ~ delete _;
	Dictionary<uint64, int> mConstantIndices = new .() ~ delete _;
	List<(MCSymbol symbol, uint64 stackSize, uint64 records)> mFunctions = new .() ~ delete _;

	public this(AsmPrinter printer)
	{
		mPrinter = printer;
	}

	/// The index of the operand after the one at index, which may be a marker with what belongs to it.
	public static int GetNextMetaArg(MachineInstr inst, int index)
	{
		if (!inst[index].IsImm)
			return index + 1;
		switch (inst[index].Imm)
		{
		case cDirectMemRefOp: return index + 3;
		case cIndirectMemRefOp: return index + 4;
		case cConstantOp: return index + 2;
		default: Runtime.FatalError("Unrecognized operand type.");
		}
	}

	TargetRegisterInfo RegisterInfo => mPrinter.CurrentFunction.mRegisterInfo;

	/// Go up the super-register chain until we hit a valid dwarf register number.
	int GetDwarfNumber(MCRegister register, out MCRegister numbered)
	{
		let registerInfo = RegisterInfo;
		numbered = register;
		var number = registerInfo.GetDwarfRegNum(register);
		if (number >= 0)
			return number;
		for (let larger in registerInfo.SuperRegs(register))
		{
			number = registerInfo.GetDwarfRegNum(larger);
			numbered = larger;
			if (number >= 0)
				return number;
		}
		Runtime.FatalError("Invalid Dwarf register number.");
	}

	/// Appends the location of an operand, and returns the index of the next one.
	int ParseOperand(MachineInstr inst, int index, CallSite site)
	{
		let operand = ref inst[index];
		if (operand.IsImm)
		{
			switch (operand.Imm)
			{
			case cDirectMemRefOp:
				let size = inst.Func.DataLayout.PointerBits() / 8;
				site.mLocations.Add(.(.Direct, size, GetDwarfNumber(inst[index + 1].Reg.Physical, ?), inst[index + 2].Imm));
				return index + 3;
			case cIndirectMemRefOp:
				let size = inst[index + 1].Imm;
				Runtime.Assert(size > 0, "Need a valid size for indirect memory locations.");
				site.mLocations.Add(.(.Indirect, (int)size, GetDwarfNumber(inst[index + 2].Reg.Physical, ?), inst[index + 3].Imm));
				return index + 4;
			case cConstantOp:
				let value = inst[index + 1].Imm;
				if ((value >= int32.MinValue) && (value <= int32.MaxValue))
					site.mLocations.Add(.(.Constant, 8, 0, value));
				else
				{
					// It does not fit into the record, so that has a place in the list of constants instead.
					if (mConstantIndices.TryAdd((uint64)value, mConstants.Count))
						mConstants.Add((uint64)value);
					site.mLocations.Add(.(.ConstantIndex, 8, 0, mConstantIndices[(uint64)value]));
				}
				return index + 2;
			default: Runtime.FatalError("Unrecognized operand type.");
			}
		}
		// The physical register number will ultimately be encoded as a DWARF regno. The stack map also records the size of a spill slot that can hold
		// the register content. (The runtime can track the actual size of the data type if it needs to.)
		if (operand.IsReg)
		{
			// Skip implicit registers (this includes our scratch registers).
			if (operand.IsImplicit)
				return index + 1;
			let registerInfo = RegisterInfo;
			let register = operand.Reg.Physical;
			let number = GetDwarfNumber(register, let numbered);
			int64 offset = 0;
			let subIndex = registerInfo.GetSubRegIndex(numbered, register);
			if (subIndex != 0)
				offset = registerInfo.GetSubRegIndexInfo(subIndex).mOffset;
			site.mLocations.Add(.(.Register, registerInfo.GetMinimalClass(register).mSpillSize / 8, number, offset));
			return index + 1;
		}
		if (operand.IsRegLiveOut)
			ParseLiveOuts(operand.Mask, site);
		return index + 1;
	}

	/// Lists the registers in the mask once for each DWARF number.
	void ParseLiveOuts(uint8* mask, CallSite site)
	{
		let registerInfo = RegisterInfo;
		let result = site.mLiveOuts;
		result.Clear();
		for (int register < registerInfo.NumRegisters)
		{
			if (!MachineOperand.Clobbers(mask, (.)register))
				result.Add(.((.)register, GetDwarfNumber((.)register, ?), registerInfo.GetMinimalClass((.)register).mSpillSize / 8));
		}
		// We don't need to keep track of a register if its super-register is already in the list. Merge entries that refer to the same dwarf register and
		// use the maximum size that needs to be spilled.
		result.Sort(scope (a, b) => (a.mDwarfNumber != b.mDwarfNumber) ? (a.mDwarfNumber <=> b.mDwarfNumber) : ((int)a.mRegister <=> (int)b.mRegister));
		int count = 0;
		for (int i < result.Count)
		{
			let next = result[i];
			if ((count > 0) && (result[count - 1].mDwarfNumber == next.mDwarfNumber))
			{
				if (next.mSize > result[count - 1].mSize)
					result[count - 1].mSize = next.mSize;
			}
			else
				result[count++] = next;
		}
		result.RemoveRange(count, result.Count - count);
	}

	void ParseStatepoint(MachineInstr inst, CallSite site)
	{
		let opers = StatepointOpers(inst);
		var index = opers.VariableIndex;
		// Calling convention, flags and the number of values for deoptimization.
		for (int i < 3)
			index = ParseOperand(inst, index, site);
		for (int64 i < inst[opers.DeoptCountIndex].Imm)
			index = ParseOperand(inst, index, site);
		var count = inst[opers.GCPointerCountIndex].Imm;
		if (count != 0)
		{
			let pointers = scope List<int>();
			var pointer = opers.FirstGCPointer;
			for (; count > 0; count--)
			{
				pointers.Add(pointer);
				pointer = GetNextMetaArg(inst, pointer);
			}
			for (let pair in opers.GetGCPointerMap(.. scope .()))
			{
				ParseOperand(inst, pointers[pair.base_], site);
				ParseOperand(inst, pointers[pair.derived], site);
			}
		}
		index = opers.AllocaCountIndex;
		let allocas = inst[index++].Imm;
		for (int64 i < allocas)
			index = ParseOperand(inst, index, site);
	}

	CallSite Record(MCSymbol label, MachineInstr inst, uint64 id)
	{
		let context = mPrinter.mContext;
		let site = new CallSite();
		site.mID = id;
		// Create an expression to calculate the offset of the callsite from function entry.
		site.mOffset = MCBinaryExpr.CreateSub(label, mPrinter.CurrentFunctionSymbolForSize, context);
		mCallSites.Add(site);
		// Record the stack size of the current function and update callsite count.
		let func = inst.Func;
		let isDynamic = func.mFrame.mHasVariableSizedObjects || func.mRegisterInfo.HasStackRealignment(func);
		let symbol = mPrinter.CurrentFunctionSymbol;
		for (var known in ref mFunctions)
		{
			if (known.symbol == symbol)
			{
				known.records++;
				return site;
			}
		}
		mFunctions.Add((symbol, isDynamic ? uint64.MaxValue : func.mFrame.mStackSize, 1));
		return site;
	}

	void ParseRest(MachineInstr inst, int start, CallSite site)
	{
		var index = start;
		while (index < inst.NumOperands)
			index = ParseOperand(inst, index, site);
	}

	public void RecordStackMap(MCSymbol label, MachineInstr inst) =>
		ParseRest(inst, StackMapOpers.cVariables, Record(label, inst, (.)inst[StackMapOpers.cID].Imm));

	public void RecordPatchPoint(MCSymbol label, MachineInstr inst)
	{
		let opers = PatchPointOpers(inst);
		let site = Record(label, inst, opers.ID);
		if (opers.IsAnyReg && opers.mHasDef)
			ParseOperand(inst, 0, site);
		ParseRest(inst, opers.StackMapStart, site);
	}

	public void RecordStatepoint(MCSymbol label, MachineInstr inst) => ParseStatepoint(inst, Record(label, inst, StatepointOpers(inst).ID));

	/// Writes the section, if there is something to say.
	public void Serialize()
	{
		if (mCallSites.IsEmpty)
			return;
		let context = mPrinter.mContext;
		let streamer = mPrinter.mStreamer;
		streamer.SwitchSection(context.ObjectFileInfo.StackMapSection);
		// Emit a dummy symbol to force section inclusion.
		streamer.EmitLabel(context.GetOrCreateSymbol("__LLVM_StackMaps"));

		// Header.
		streamer.EmitIntValue(cVersion, 1);
		streamer.EmitIntValue(0, 1); // Reserved.
		streamer.EmitInt16(0); // Reserved.
		streamer.EmitInt32((.)mFunctions.Count);
		streamer.EmitInt32((.)mConstants.Count);
		streamer.EmitInt32((.)mCallSites.Count);
		for (let func in mFunctions)
		{
			streamer.EmitSymbolValue(func.symbol, 8);
			streamer.EmitIntValue(func.stackSize, 8);
			streamer.EmitIntValue(func.records, 8);
		}
		for (let constant in mConstants)
			streamer.EmitIntValue(constant, 8);
		for (let site in mCallSites)
			EmitCallSite(streamer, site);
		streamer.AddBlankLine();
		ClearAndDeleteItems!(mCallSites);
		mConstants.Clear();
		mConstantIndices.Clear();
	}

	void EmitCallSite(MCStreamer streamer, CallSite site)
	{
		// Verify stack map entry. It's better to communicate a problem to the runtime system than crash in case of in-process compilation. Currently, we do
		// simple overflow checks, but we may eventually communicate other compilation errors this way.
		if ((site.mLocations.Count > uint16.MaxValue) || (site.mLiveOuts.Count > uint16.MaxValue))
		{
			streamer.EmitIntValue(uint64.MaxValue, 8); // Invalid ID.
			streamer.EmitValue(site.mOffset, 4);
			streamer.EmitInt16(0); // Reserved.
			streamer.EmitInt16(0); // 0 locations.
			streamer.EmitInt16(0); // padding.
			streamer.EmitInt16(0); // 0 live-out registers.
			streamer.EmitInt32(0); // padding.
			return;
		}
		streamer.EmitIntValue(site.mID, 8);
		streamer.EmitValue(site.mOffset, 4);
		// Reserved for flags.
		streamer.EmitInt16(0);
		streamer.EmitInt16((.)site.mLocations.Count);
		for (let location in site.mLocations)
		{
			streamer.EmitIntValue(location.mType.Underlying, 1);
			streamer.EmitIntValue(0, 1); // Reserved
			streamer.EmitInt16((.)location.mSize);
			streamer.EmitInt16((.)location.mRegister);
			streamer.EmitInt16(0); // Reserved
			streamer.EmitInt32((uint64)location.mOffset);
		}
		// Emit alignment to 8 byte.
		streamer.EmitValueToAlignment(8);
		// Num live-out registers and padding to align to 4 byte.
		streamer.EmitInt16(0);
		streamer.EmitInt16((.)site.mLiveOuts.Count);
		for (let liveOut in site.mLiveOuts)
		{
			streamer.EmitInt16((.)liveOut.mDwarfNumber);
			streamer.EmitIntValue(0, 1);
			streamer.EmitIntValue((.)liveOut.mSize, 1);
		}
		// Emit alignment to 8 byte.
		streamer.EmitValueToAlignment(8);
	}
}
