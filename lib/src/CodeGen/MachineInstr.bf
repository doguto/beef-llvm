// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MachineInstr.h and llvm/lib/CodeGen/MachineInstr.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

/// An instruction of the target, or one of the pseudo instructions that are replaced before printing.
class MachineInstr
{
	public enum Flags : uint32
	{
		case None = 0;
		case FrameSetup = 1 << 0;
		case FrameDestroy = 1 << 1;
		/// The instruction in front of this one is in the same bundle.
		case BundledPred = 1 << 2;
		case BundledSucc = 1 << 3;
		case FmNoNans = 1 << 4;
		case FmNoInfs = 1 << 5;
		case FmNsz = 1 << 6;
		case FmArcp = 1 << 7;
		case FmContract = 1 << 8;
		case FmAfn = 1 << 9;
		case FmReassoc = 1 << 10;
		case NoUWrap = 1 << 11;
		case NoSWrap = 1 << 12;
		case IsExact = 1 << 13;
		case NoFPExcept = 1 << 14;
		case NoMerge = 1 << 15;
		case Unpredictable = 1 << 16;
		case NoConvergent = 1 << 17;
		case NonNeg = 1 << 18;
		case Disjoint = 1 << 19;
		case NoUSWrap = 1 << 20;
		case SameSign = 1 << 21;
		case InBounds = 1 << 22;
		case LRSplit = 1 << 23;
	}

	/// What a question about a property means for bundles.
	public enum Query : uint8
	{
		/// Only this instruction counts.
		case Ignore, Any, All;
	}

	public enum Check : uint8
	{
		case Defs, KillDead, IgnoreDefs, IgnoreVirtualDefs;
	}

	/// What few instructions have.
	class Extra
	{
		public MCSymbol mPreSymbol;
		public MCSymbol mPostSymbol;
		public MDNode mHeapAllocMarker;
		public MDNode mPCSections;
		public MDNode mMMRA;
		public Value mDeactivationSymbol;
		public uint32 mCFIType;
	}

	const int cTiedMax = 15;

	MCInstrDesc mDescriptor;
	MachineOperand* mOperandArray ~ delete _;
	int32 mCount;
	int32 mCapacity;
	public MachineBasicBlock mParent;
	/// Neighbors in the block, inside of bundles too.
	public MachineInstr mPrev;
	public MachineInstr mNext;
	public Flags mFlags;
	/// Position in the function while live intervals of the simple pipeline exist.
	public int32 mSlot;
	/// Target specific prefixes, for x86 the X86.IP_ constants. Upstream has them only in MCInst.
	public uint32 mAsmFlags;
	/// Must stay even if nobody uses the result. Only set by the simple instruction selector.
	public bool mIsVolatile;
	/// Had a longer encoding before the target replaced it. Upstream has a flag for the assembly printer.
	public bool mIsCompressed;
	/// The number that DBG_INSTR_REF refers to, or 0.
	public int32 mDebugInstrNum;
	/// A DILocation, or null.
	public MDNode mDebugLoc;
	Span<MachineMemOperand> mMemory;
	Extra mExtra ~ delete _;

	/// Belongs to the caller until it is inserted into a block.
	public this(MCInstrDesc desc, bool withImplicitOperands = false, MDNode debugLoc = null)
	{
		mDescriptor = desc;
		mDebugLoc = debugLoc;
		let count = desc.NumOperands + desc.mImplicitDefs.Length + desc.mImplicitUses.Length;
		if (count != 0)
			Reserve(count);
		if (withImplicitOperands)
			AddImplicitOperands();
	}

	/// A copy that is in no block and no bundle.
	public MachineInstr Clone()
	{
		let copy = new MachineInstr(mDescriptor, false, mDebugLoc);
		copy.Reserve(mCount);
		for (int i < mCount)
			copy.Add(mOperandArray[i]);
		// Add ties what the opcode ties, but the original can have other ties.
		for (int i < mCount)
		{
			if (mOperandArray[i].IsReg)
				copy.mOperandArray[i].TiedTo = mOperandArray[i].TiedTo;
		}
		copy.mFlags = mFlags & ~(Flags)(.BundledPred | .BundledSucc);
		copy.mAsmFlags = mAsmFlags;
		copy.mIsVolatile = mIsVolatile;
		copy.mMemory = mMemory;
		copy.CloneSymbols(this);
		if (mExtra != null)
		{
			copy.CFIType = CFIType;
			copy.DeactivationSymbol = DeactivationSymbol;
		}
		return copy;
	}

	/// The descriptor. Changing it does not change the operands.
	public MCInstrDesc mDesc
	{
		get => mDescriptor;
		set
		{
			if (mParent?.mFunc.mObserver != null)
				mParent.mFunc.mObserver.OnChangeDesc(this, value);
			mDescriptor = value;
		}
	}

	public MachineFunction Func => mParent.mFunc;
	public int Opcode => mDescriptor.mOpcode;
	public int NumOperands => mCount;
	public Span<MachineOperand> mOperands => .(mOperandArray, mCount);
	public ref MachineOperand this[int index]
	{
		get
		{
			Runtime.Assert((uint)index < (uint)mCount, "no such operand");
			return ref mOperandArray[index];
		}
	}
	public MachineRegisterInfo RegInfo => (mParent != null) ? mParent.mFunc.mRegInfo : null;
	public int IndexOf(MachineOperand* operand) => operand - mOperandArray;

	// Operands

	void Reserve(int count)
	{
		if (count <= mCapacity)
			return;
		var capacity = Math.Max(mCapacity, 1);
		while (capacity < count)
			capacity *= 2;
		let old = mOperandArray;
		let array = new MachineOperand[capacity]*;
		if (old != null)
			MoveOperands(array, old, mCount);
		mOperandArray = array;
		mCapacity = capacity;
		delete old;
	}

	/// The places may overlap.
	void MoveOperands(MachineOperand* dest, MachineOperand* source, int count)
	{
		let regInfo = RegInfo;
		if (regInfo == null)
			Internal.MemMove(dest, source, count * strideof(MachineOperand));
		else if (dest < source)
		{
			for (int i < count)
				regInfo.MoveOperand(dest + i, source + i);
		}
		else
		{
			for (int i = count - 1; i >= 0; i--)
				regInfo.MoveOperand(dest + i, source + i);
		}
	}

	/// Adds an operand. All others go in front of the implicit registers. Ties and early clobbers come from the descriptor.
	public MachineInstr Add(MachineOperand operand)
	{
		int position = mCount;
		let isImplicit = operand.IsReg && operand.IsImplicit;
		if (!isImplicit && !IsInlineAsm)
		{
			while ((position > 0) && mOperandArray[position - 1].IsReg && mOperandArray[position - 1].IsImplicit)
				position--;
		}
		Insert(position, operand);
		return this;
	}

	/// Adds an operand at a place. Ties of the operands behind it must be set again.
	public void Insert(int position, MachineOperand operand)
	{
		if (mCount == mCapacity)
			Reserve(mCount + 1);
		if (position != mCount)
			MoveOperands(mOperandArray + position + 1, mOperandArray + position, mCount - position);
		mCount++;
		let added = &mOperandArray[position];
		*added = operand;
		added.mParent = this;
		if (!added.IsReg)
			return;
		added.Detach();
		added.TiedTo = 0;
		if (let regInfo = RegInfo)
			regInfo.AddToUseList(added);
		if (!added.IsImplicit && (position < mDescriptor.NumOperands))
		{
			if (added.IsUse)
			{
				let def = mDescriptor.GetTiedTo(position);
				if (def >= 0)
					TieOperands(def, position);
			}
			if (mDescriptor.mOperands[position].mEarlyClobber)
				added.IsEarlyClobber = true;
		}
		if (added.IsUse && IsDebugInstr)
			added.IsDebug = true;
	}

	public void RemoveOperand(int index)
	{
		Runtime.Assert((uint)index < (uint)mCount, "no such operand");
		UntieOperand(index);
		for (int i = index + 1; i < mCount; i++)
			Runtime.Assert(!mOperandArray[i].IsTied, "cannot move tied operands");
		if (mOperandArray[index].IsReg)
		{
			if (let regInfo = RegInfo)
				regInfo.RemoveFromUseList(&mOperandArray[index]);
		}
		if (index + 1 < mCount)
			MoveOperands(mOperandArray + index, mOperandArray + index + 1, mCount - index - 1);
		mCount--;
	}

	/// Drops the values that a PHI has for a predecessor.
	public void RemovePHIValuesFor(MachineBasicBlock predecessor)
	{
		for (int i = mCount - 1; i >= 2; i -= 2)
		{
			if (mOperandArray[i].Block != predecessor)
				continue;
			RemoveOperand(i);
			RemoveOperand(i - 1);
		}
	}

	public MachineInstr Def(Register register) => Add(.Def(register));
	public MachineInstr Def(Register register, RegState state, int subReg = 0) => Add(.Def(register, state, subReg));
	public MachineInstr Use(Register register, int subReg = 0) => Add(.Use(register, subReg));
	public MachineInstr Use(Register register, RegState state, int subReg = 0) => Add(.Use(register, state, subReg));
	/// Adds a definition or a use, as state says.
	public MachineInstr Reg(Register register, RegState state = .None, int subReg = 0) => Add(.Reg(register, state, subReg));
	public MachineInstr Imm(int64 value) => Add(.Imm(value));
	public MachineInstr Block(MachineBasicBlock block) => Add(.Block(block));
	public MachineInstr Frame(int index, int64 offset = 0) => Add(.Frame(index, offset));
	public MachineInstr ImplicitUse(Register register) => Add(.Implicit(register));
	public MachineInstr ImplicitDef(Register register) => Add(.Implicit(register, true));
	public MachineInstr With(Flags flags)
	{
		mFlags |= flags;
		return this;
	}
	public MachineInstr With(MachineMemOperand memory, MachineFunction func)
	{
		AddMemOperand(memory, func);
		return this;
	}

	public void AddImplicitOperands()
	{
		for (let register in mDescriptor.mImplicitDefs)
			Add(.Implicit(register, true));
		for (let register in mDescriptor.mImplicitUses)
			Add(.Implicit(register));
	}

	/// Adds the implicit registers and masks of another instruction.
	public void CopyImplicitOperands(MachineInstr other)
	{
		for (int i = other.mDescriptor.NumOperands; i < other.mCount; i++)
		{
			let operand = ref other.mOperandArray[i];
			if ((operand.IsReg && operand.IsImplicit) || operand.IsRegMask)
				Add(operand);
		}
	}

	/// Called by the block.
	public void AddToUseLists(MachineRegisterInfo regInfo)
	{
		for (int i < mCount)
		{
			if (mOperandArray[i].IsReg)
				regInfo.AddToUseList(&mOperandArray[i]);
		}
	}
	public void RemoveFromUseLists(MachineRegisterInfo regInfo)
	{
		for (int i < mCount)
		{
			if (mOperandArray[i].IsReg)
				regInfo.RemoveFromUseList(&mOperandArray[i]);
		}
	}

	/// Those that the descriptor lists, and for variadic opcodes all up to the implicit registers.
	public int NumExplicitOperands
	{
		get
		{
			var count = mDescriptor.NumOperands;
			if (!mDescriptor.IsVariadic)
				return count;
			while ((count < mCount) && !(mOperandArray[count].IsReg && mOperandArray[count].IsImplicit))
				count++;
			return count;
		}
	}

	public int NumExplicitDefs
	{
		get
		{
			int count = mDescriptor.mNumDefs;
			if (!mDescriptor.IsVariadic)
				return count;
			while ((count < mCount) && mOperandArray[count].IsDef && !mOperandArray[count].IsImplicit)
				count++;
			return count;
		}
	}

	public bool HasRegisterMask
	{
		get
		{
			for (int i < mCount)
			{
				if (mOperandArray[i].IsRegMask)
					return true;
			}
			return false;
		}
	}

	// Ties

	public void TieOperands(int def, int use)
	{
		var defOperand = ref this[def];
		var useOperand = ref this[use];
		Runtime.Assert(defOperand.IsDef && useOperand.IsUse && !defOperand.IsTied && !useOperand.IsTied, "these operands cannot be tied");
		if (def >= cTiedMax)
			Runtime.Assert(IsInlineAsm || (Opcode == TargetOpcode.STATEPOINT), "the tied definition is too far away");
		else if ((use >= cTiedMax) && !IsInlineAsm)
			Runtime.Assert(def < cTiedMax);
		useOperand.TiedTo = Math.Min(def + 1, cTiedMax);
		defOperand.TiedTo = Math.Min(use + 1, cTiedMax);
	}

	public void UntieOperand(int index)
	{
		if (!this[index].IsTied)
			return;
		mOperandArray[FindTiedOperand(index)].TiedTo = 0;
		mOperandArray[index].TiedTo = 0;
	}

	/// The operand behind a value that a stack map records.
	int NextMetaArg(int index)
	{
		if (!mOperandArray[index].IsImm)
			return index + 1;
		// The markers of StackMaps: a constant, or memory whose address or address of the address follows.
		switch (mOperandArray[index].Imm)
		{
		case 0: return index + 3;
		case 1: return index + 4;
		case 2: return index + 2;
		default: Runtime.FatalError("unknown marker in a STATEPOINT");
		}
	}

	/// The definitions of a STATEPOINT belong to its pointers for the garbage collector that are in registers, in this order.
	int FindTiedStatepointOperand(int index)
	{
		let defCount = NumExplicitDefs;
		// Arguments of the call, the calling convention, flags and values for deoptimization come first.
		var use = defCount + 4 + (int)mOperandArray[defCount + 2].Imm + 5;
		var count = mOperandArray[use++].Imm;
		while (count-- > 0)
			use = NextMetaArg(use);
		use += 2;
		for (int def < defCount)
		{
			while (!mOperandArray[use].IsReg)
				use = NextMetaArg(use);
			if (index == def)
				return use;
			if (index == use)
				return def;
			use++;
		}
		Runtime.FatalError("the tied use is missing");
	}

	/// The operand that must be the same register.
	public int FindTiedOperand(int index)
	{
		let operand = ref this[index];
		Runtime.Assert(operand.IsTied, "the operand is not tied");
		if (operand.TiedTo < cTiedMax)
			return operand.TiedTo - 1;
		if (!IsInlineAsm)
		{
			if (Opcode == TargetOpcode.STATEPOINT)
				return FindTiedStatepointOperand(index);
			if (operand.IsUse)
				return cTiedMax - 1;
			for (int i = cTiedMax - 1; i < mCount; i++)
			{
				if (mOperandArray[i].IsUse && (mOperandArray[i].TiedTo == index + 1))
					return i;
			}
			Runtime.FatalError("the tied use is missing");
		}
		// The groups of inline assembly tell where the other operand is.
		let groups = scope List<int>();
		int ownGroup = -1;
		int next = 0;
		for (int i = InlineAsmFlag.cFirstOperand; i < mCount; i = next)
		{
			let group = groups.Count;
			groups.Add(i);
			let flag = InlineAsmFlag(mOperandArray[i].Imm);
			next = i + 1 + flag.mCount;
			if ((index > i) && (index < next))
				ownGroup = group;
			let tiedGroup = flag.MatchedGroup;
			if (tiedGroup < 0)
				continue;
			let delta = i - groups[tiedGroup];
			if (ownGroup == group)
				return index - delta;
			if (ownGroup == tiedGroup)
				return index + delta;
		}
		Runtime.FatalError("invalid tied operand of inline assembly");
	}

	/// The definition that a use is tied to, or -1.
	public int GetTiedDef(int use)
	{
		let operand = ref this[use];
		return (operand.IsUse && operand.IsTied) ? FindTiedOperand(use) : -1;
	}
	public bool IsRegTiedToDef(int use) => GetTiedDef(use) >= 0;
	/// The use that a definition is tied to, or -1.
	public int GetTiedUse(int def)
	{
		let operand = ref this[def];
		return (operand.IsDef && operand.IsTied) ? FindTiedOperand(def) : -1;
	}
	public bool IsRegTiedToUse(int def) => GetTiedUse(def) >= 0;

	/// Whether the ties are not those of the descriptor, so that text has to name them.
	public bool HasComplexTies
	{
		get
		{
			if (Opcode == TargetOpcode.STATEPOINT)
				return true;
			for (int i < mCount)
			{
				let operand = ref mOperandArray[i];
				if (operand.IsUse && (mDescriptor.GetTiedTo(i) != (operand.IsTied ? FindTiedOperand(i) : -1)))
					return true;
			}
			return false;
		}
	}

	// Memory operands and rare properties

	public Span<MachineMemOperand> MemOperands => mMemory;
	public bool HasOneMemOperand => mMemory.Length == 1;

	/// The list is copied.
	public void SetMemOperands(Span<MachineMemOperand> operands, MachineFunction func)
	{
		if (operands.IsEmpty)
		{
			mMemory = .();
			return;
		}
		let copy = new:(func.mAlloc) MachineMemOperand[operands.Length]*;
		operands.CopyTo(.(copy, operands.Length));
		mMemory = .(copy, operands.Length);
	}
	public void DropMemOperands() => mMemory = .();
	public void AddMemOperand(MachineMemOperand operand, MachineFunction func)
	{
		let list = scope List<MachineMemOperand>();
		list.AddRange(mMemory);
		list.Add(operand);
		SetMemOperands(list, func);
	}
	/// Both instructions must be in the same function.
	public void CloneMemOperands(MachineInstr other) => mMemory = other.mMemory;

	/// Takes the memory operands of instructions that this one replaces.
	public void CloneMergedMemOperands(List<MachineInstr> others, MachineFunction func)
	{
		if (others.IsEmpty || others[0].mMemory.IsEmpty)
		{
			DropMemOperands();
			return;
		}
		if (others.Count == 1)
		{
			CloneMemOperands(others[0]);
			return;
		}
		bool IsSame(Span<MachineMemOperand> a, Span<MachineMemOperand> b)
		{
			if (a.Length != b.Length)
				return false;
			for (int i < a.Length)
			{
				if (!a[i].IsSame(b[i]))
					return false;
			}
			return true;
		}
		let merged = scope List<MachineMemOperand>();
		merged.AddRange(others[0].mMemory);
		for (int i = 1; i < others.Count; i++)
		{
			let list = others[i].mMemory;
			if (IsSame(others[0].mMemory, list))
				continue;
			// Something is unknown about this one, and so about all.
			if (list.IsEmpty)
			{
				DropMemOperands();
				return;
			}
			merged.AddRange(list);
		}
		SetMemOperands(merged, func);
	}

	Extra NeedExtra() => mExtra ?? (mExtra = new .());

	public MCSymbol PreSymbol { get => mExtra?.mPreSymbol; set { if (value != PreSymbol) NeedExtra().mPreSymbol = value; } }
	public MCSymbol PostSymbol { get => mExtra?.mPostSymbol; set { if (value != PostSymbol) NeedExtra().mPostSymbol = value; } }
	public MDNode HeapAllocMarker { get => mExtra?.mHeapAllocMarker; set { if (value != HeapAllocMarker) NeedExtra().mHeapAllocMarker = value; } }
	public MDNode PCSections { get => mExtra?.mPCSections; set { if (value != PCSections) NeedExtra().mPCSections = value; } }
	public MDNode MMRA { get => mExtra?.mMMRA; set { if (value != MMRA) NeedExtra().mMMRA = value; } }
	public Value DeactivationSymbol { get => mExtra?.mDeactivationSymbol; set { if (value != DeactivationSymbol) NeedExtra().mDeactivationSymbol = value; } }
	public uint32 CFIType { get => (mExtra != null) ? mExtra.mCFIType : 0; set { if (value != CFIType) NeedExtra().mCFIType = value; } }

	/// Takes over what describes the source of an instruction that this one replaces, besides the location. Returns this.
	public MachineInstr CopyMetadata(MachineInstr other)
	{
		if ((other.mExtra != null) || (mExtra != null))
		{
			PCSections = other.PCSections;
			MMRA = other.MMRA;
		}
		return this;
	}

	public void CloneSymbols(MachineInstr other)
	{
		if ((other.mExtra == null) && (mExtra == null))
			return;
		PreSymbol = other.PreSymbol;
		PostSymbol = other.PostSymbol;
		HeapAllocMarker = other.HeapAllocMarker;
		PCSections = other.PCSections;
		MMRA = other.MMRA;
	}

	// Bundles

	public bool HasFlag(Flags flag) => (mFlags & flag) != 0;
	public void SetFlag(Flags flag, bool value = true)
	{
		if (value)
			mFlags |= flag;
		else
			mFlags &= ~flag;
	}

	public bool IsBundledWithPred => HasFlag(.BundledPred);
	public bool IsBundledWithSucc => HasFlag(.BundledSucc);
	public bool IsBundled => HasFlag(.BundledPred | .BundledSucc);
	public bool IsInsideBundle => HasFlag(.BundledPred);

	public void BundleWithPred()
	{
		Runtime.Assert(!IsBundledWithPred, "already bundled with its predecessor");
		SetFlag(.BundledPred);
		mPrev.SetFlag(.BundledSucc);
	}
	public void BundleWithSucc()
	{
		Runtime.Assert(!IsBundledWithSucc, "already bundled with its successor");
		SetFlag(.BundledSucc);
		mNext.SetFlag(.BundledPred);
	}
	public void UnbundleFromPred()
	{
		SetFlag(.BundledPred, false);
		mPrev.SetFlag(.BundledSucc, false);
	}
	public void UnbundleFromSucc()
	{
		SetFlag(.BundledSucc, false);
		mNext.SetFlag(.BundledPred, false);
	}

	/// The first instruction of the bundle, or this one if there is no bundle.
	public MachineInstr BundleStart
	{
		get
		{
			var inst = this;
			while (inst.IsBundledWithPred)
				inst = inst.mPrev;
			return inst;
		}
	}
	public MachineInstr BundleLast
	{
		get
		{
			var inst = this;
			while (inst.IsBundledWithSucc)
				inst = inst.mNext;
			return inst;
		}
	}
	/// The next instruction that is not in the same bundle, or null.
	public MachineInstr NextBundle => BundleLast.mNext;
	/// The start of the bundle in front of this one, or null.
	public MachineInstr PrevBundle
	{
		get
		{
			let previous = BundleStart.mPrev;
			return (previous != null) ? previous.BundleStart : null;
		}
	}
	/// Instructions that follow in the bundle.
	public int BundleSize
	{
		get
		{
			int size = 0;
			for (var inst = this; inst.IsBundledWithSucc; inst = inst.mNext)
				size++;
			return size;
		}
	}

	/// Walks the instruction and the ones that follow in its bundle.
	public BundleEnumerator Bundle => .(this);

	public struct BundleEnumerator : IEnumerator<MachineInstr>, IEnumerable<MachineInstr>
	{
		MachineInstr mNext;

		public this(MachineInstr first)
		{
			mNext = first;
		}

		public Self GetEnumerator() => this;

		public Result<MachineInstr> GetNext() mut
		{
			if (mNext == null)
				return .Err;
			let inst = mNext;
			mNext = inst.IsBundledWithSucc ? inst.mNext : null;
			return inst;
		}
	}

	// Properties

	public bool Has(MCInstrFlag flag, Query query = .Any)
	{
		if ((query == .Ignore) || !IsBundled || IsBundledWithPred)
			return mDescriptor.Has(flag);
		for (var inst = this; true; inst = inst.mNext)
		{
			if (inst.mDescriptor.Has(flag))
			{
				if (query == .Any)
					return true;
			}
			else if ((query == .All) && !inst.IsBundle)
				return false;
			if (!inst.IsBundledWithSucc)
				return query == .All;
		}
	}

	public bool IsVariadic => mDescriptor.IsVariadic;
	public bool IsPseudo => mDescriptor.IsPseudo;
	public bool IsPreISelOpcode => mDescriptor.Has(.PreISelOpcode);
	/// The same without the instructions that only say something about a value.
	public bool IsPreISelGenericOpcode => (Opcode >= TargetOpcode.PRE_ISEL_GENERIC_OPCODE_START) && (Opcode <= TargetOpcode.PRE_ISEL_GENERIC_OPCODE_END);
	public bool IsMetaInstruction => mDescriptor.Has(.Meta);
	public bool IsReturn => Has(.Return);
	public bool IsEHScopeReturn => Has(.EHScopeReturn);
	public bool IsCall => Has(.Call);
	public bool IsBarrier => Has(.Barrier);
	public bool IsTerminator => Has(.Terminator);
	public bool IsBranch => Has(.Branch);
	public bool IsIndirectBranch => Has(.IndirectBranch);
	public bool IsConditionalBranch => IsBranch && !IsBarrier && !IsIndirectBranch;
	public bool IsUnconditionalBranch => IsBranch && IsBarrier && !IsIndirectBranch;
	public bool IsPredicable => Has(.Predicable, .All);
	public bool IsCompare => mDescriptor.IsCompare;
	public bool IsMoveImmediate => mDescriptor.IsMoveImmediate;
	public bool IsMoveReg => mDescriptor.IsMoveReg;
	public bool IsBitcast => mDescriptor.Has(.Bitcast);
	public bool IsSelect => mDescriptor.Has(.Select);
	public bool IsNotDuplicable => (PreSymbol != null) || (PostSymbol != null) || Has(.NotDuplicable);
	public bool CanFoldAsLoad => mDescriptor.Has(.FoldableAsLoad);
	public bool IsRegSequenceLike => mDescriptor.Has(.RegSequence);
	public bool IsExtractSubregLike => mDescriptor.Has(.ExtractSubreg);
	public bool IsInsertSubregLike => mDescriptor.Has(.InsertSubreg);
	public bool IsCommutable => mDescriptor.IsCommutable;
	public bool IsConvertibleTo3Addr => mDescriptor.Has(.ConvertibleTo3Addr);
	public bool UsesCustomInserter => mDescriptor.Has(.UsesCustomInserter);
	public bool HasPostISelHook => mDescriptor.Has(.HasPostISelHook);
	public bool IsRematerializable => Has(.Rematerializable, .All);
	public bool IsAsCheapAsAMove => Has(.CheapAsAMove, .All);
	public bool HasExtraSrcRegAllocReq => Has(.ExtraSrcRegAllocReq);
	public bool HasExtraDefRegAllocReq => Has(.ExtraDefRegAllocReq);

	bool HasAsmFlag(int flag) => IsInlineAsm && (mCount > InlineAsmFlag.cExtraInfo) && ((this[InlineAsmFlag.cExtraInfo].Imm & flag) != 0);

	public bool IsConvergent => HasAsmFlag(InlineAsmFlag.cExtraIsConvergent) || (!HasFlag(.NoConvergent) && Has(.Convergent));
	public bool MayLoad => MayLoadIn(.Any);
	public bool MayStore => MayStoreIn(.Any);
	public bool MayLoadIn(Query query) => HasAsmFlag(InlineAsmFlag.cExtraMayLoad) || Has(.MayLoad, query);
	public bool MayStoreIn(Query query) => HasAsmFlag(InlineAsmFlag.cExtraMayStore) || Has(.MayStore, query);
	public bool MayLoadOrStore => MayLoad || MayStore;
	public bool MayRaiseFPException => Has(.MayRaiseFPException) && !HasFlag(.NoFPExcept);
	public bool HasUnmodeledSideEffects => Has(.UnmodeledSideEffects) || HasAsmFlag(InlineAsmFlag.cExtraHasSideEffects);
	public bool IsStackAligningInlineAsm => HasAsmFlag(InlineAsmFlag.cExtraIsAlignStack);

	// Opcodes that every target has

	public bool IsEHLabel => Opcode == TargetOpcode.EH_LABEL;
	public bool IsLifetimeMarker => (Opcode == TargetOpcode.LIFETIME_START) || (Opcode == TargetOpcode.LIFETIME_END);
	public bool IsLabel => IsEHLabel || (Opcode == TargetOpcode.GC_LABEL) || (Opcode == TargetOpcode.ANNOTATION_LABEL);
	public bool IsCFIInstruction => Opcode == TargetOpcode.CFI_INSTRUCTION;
	public bool IsPseudoProbe => Opcode == TargetOpcode.PSEUDO_PROBE;
	/// Must not be moved relative to other instructions.
	public bool IsPosition => IsLabel || IsCFIInstruction;
	public bool IsNonListDebugValue => Opcode == TargetOpcode.DBG_VALUE;
	public bool IsDebugValueList => Opcode == TargetOpcode.DBG_VALUE_LIST;
	public bool IsDebugValue => IsNonListDebugValue || IsDebugValueList;
	public bool IsDebugLabel => Opcode == TargetOpcode.DBG_LABEL;
	public bool IsDebugRef => Opcode == TargetOpcode.DBG_INSTR_REF;
	public bool IsDebugPHI => Opcode == TargetOpcode.DBG_PHI;
	public bool IsDebugInstr => (Opcode >= TargetOpcode.DBG_VALUE) && (Opcode <= TargetOpcode.DBG_LABEL);
	public bool IsDebugOrPseudoInstr => IsDebugInstr || IsPseudoProbe;
	public bool IsJumpTableDebugInfo => Opcode == TargetOpcode.JUMP_TABLE_DEBUG_INFO;
	public bool IsPHI => (Opcode == TargetOpcode.PHI) || (Opcode == TargetOpcode.G_PHI);
	public bool IsKill => Opcode == TargetOpcode.KILL;
	public bool IsImplicitDef => Opcode == TargetOpcode.IMPLICIT_DEF;
	public bool IsInlineAsm => (Opcode == TargetOpcode.INLINEASM) || (Opcode == TargetOpcode.INLINEASM_BR);
	public bool IsInsertSubreg => Opcode == TargetOpcode.INSERT_SUBREG;
	public bool IsExtractSubreg => Opcode == TargetOpcode.EXTRACT_SUBREG;
	public bool IsSubregToReg => Opcode == TargetOpcode.SUBREG_TO_REG;
	public bool IsRegSequence => Opcode == TargetOpcode.REG_SEQUENCE;
	public bool IsBundle => Opcode == TargetOpcode.BUNDLE;
	public bool IsCopy => Opcode == TargetOpcode.COPY;
	public bool IsFullCopy => IsCopy && (this[0].SubReg == 0) && (this[1].SubReg == 0);
	public bool IsFakeUse => Opcode == TargetOpcode.FAKE_USE;
	public bool IsCopyLike => IsCopy || IsSubregToReg;
	public bool IsIdentityCopy => IsCopy && (this[0].Reg == this[1].Reg) && (this[0].SubReg == this[1].SubReg);

	/// Whether the instruction becomes no machine code, or usually none.
	public bool IsTransient
	{
		get
		{
			switch (Opcode)
			{
			case TargetOpcode.PHI, TargetOpcode.G_PHI, TargetOpcode.COPY, TargetOpcode.COPY_LANEMASK, TargetOpcode.INSERT_SUBREG,
				TargetOpcode.SUBREG_TO_REG, TargetOpcode.REG_SEQUENCE: return true;
			default: return IsMetaInstruction;
			}
		}
	}

	public bool IsCandidateForAdditionalCallInfo(Query query = .Ignore)
	{
		if (!Has(.Call, query))
			return false;
		switch (Opcode)
		{
		case TargetOpcode.PATCHPOINT, TargetOpcode.STACKMAP, TargetOpcode.STATEPOINT, TargetOpcode.FENTRY_CALL: return false;
		default: return true;
		}
	}
	public bool ShouldUpdateAdditionalCallInfo => IsCandidateForAdditionalCallInfo(IsBundle ? .Any : .Ignore);

	// Debug values

	/// The range of the operands that say where a variable is.
	public (int first, int end) DebugOperandRange => IsNonListDebugValue ? (0, 1) : (2, mCount);
	public ref MachineOperand DebugVariable => ref this[IsNonListDebugValue ? 2 : 0];
	public ref MachineOperand DebugExpression => ref this[IsNonListDebugValue ? 3 : 1];

	public bool HasDebugOperandForReg(Register register)
	{
		let (first, end) = DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (mOperandArray[i].IsReg && (mOperandArray[i].Reg == register))
				return true;
		}
		return false;
	}

	/// Whether a debug value has no location.
	public bool IsUndefDebugValue
	{
		get
		{
			if (!IsDebugValue)
				return false;
			let (first, end) = DebugOperandRange;
			for (int i = first; i < end; i++)
			{
				if (mOperandArray[i].IsReg && !mOperandArray[i].Reg.IsValid)
					return true;
			}
			return false;
		}
	}

	public bool IsDebugValueLike => IsDebugValue || IsDebugRef;
	/// Whether this describes the value that a register had on entry.
	public bool IsDebugEntryValue => IsDebugValue && DIExpr.IsEntryValue((MDNode)DebugExpression.Metadata);
	/// Whether the location is memory that a register points to.
	public bool IsIndirectDebugValue => IsNonListDebugValue && this[1].IsImm;

	/// The variable, or part of one, that a DBG_VALUE or DBG_INSTR_REF is about.
	public BeefLLVM.IR.DebugVariable DescribedVariable => .((MDNode)DebugVariable.Metadata, DIExpr.GetFragment((MDNode)DebugExpression.Metadata), mDebugLoc.GetNode("inlinedAt"));

	/// Whether both say the same about the same variable.
	public bool IsEquivalentDbgInstr(MachineInstr other)
	{
		if (!IsDebugValueLike || !other.IsDebugValueLike || (mDebugLoc != other.mDebugLoc) ||
			(DebugVariable.Metadata != other.DebugVariable.Metadata))
			return false;
		let (first, end) = DebugOperandRange;
		let (otherFirst, otherEnd) = other.DebugOperandRange;
		if (end - first != otherEnd - otherFirst)
			return false;
		for (int i < end - first)
		{
			if (!this[first + i].IsIdenticalTo(other[otherFirst + i]))
				return false;
		}
		return DIExpr.IsEqual((MDNode)DebugExpression.Metadata, IsIndirectDebugValue, (MDNode)other.DebugExpression.Metadata, other.IsIndirectDebugValue);
	}

	public void SetDebugValueUndef()
	{
		let (first, end) = DebugOperandRange;
		for (int i = first; i < end; i++)
		{
			if (mOperandArray[i].IsReg)
			{
				mOperandArray[i].Reg = .None;
				mOperandArray[i].SubReg = 0;
			}
		}
	}

	// Comparing

	public bool IsIdenticalTo(MachineInstr other, Check check = .Defs)
	{
		if ((other.Opcode != Opcode) || (other.mCount != mCount))
			return false;
		if (IsBundle)
		{
			var a = this, b = other;
			while (a.IsBundledWithSucc && b.IsBundledWithSucc)
			{
				a = a.mNext;
				b = b.mNext;
				if (!a.IsIdenticalTo(b, check))
					return false;
			}
			if (a.IsBundledWithSucc || b.IsBundledWithSucc)
				return false;
		}
		for (int i < mCount)
		{
			let operand = ref mOperandArray[i];
			let otherOperand = ref other.mOperandArray[i];
			if (operand.IsDef)
			{
				if ((check == .IgnoreDefs) || ((check == .IgnoreVirtualDefs) && operand.Reg.IsVirtual && otherOperand.IsReg && otherOperand.Reg.IsVirtual))
					continue;
				if (!operand.IsIdenticalTo(otherOperand) || ((check == .KillDead) && (operand.IsDead != otherOperand.IsDead)))
					return false;
			}
			else if (!operand.IsIdenticalTo(otherOperand) || ((check == .KillDead) && operand.IsReg && (operand.IsKill != otherOperand.IsKill)))
				return false;
		}
		if (IsDebugInstr && (mDebugLoc != null) && (other.mDebugLoc != null) && (mDebugLoc != other.mDebugLoc))
			return false;
		if ((mExtra == null) && (other.mExtra == null))
			return true;
		return (PreSymbol == other.PreSymbol) && (PostSymbol == other.PostSymbol) && (!IsCall || (CFIType == other.CFIType)) &&
			(DeactivationSymbol == other.DeactivationSymbol);
	}

	/// Equal for instructions that are identical apart from virtual registers they define.
	public int ExpressionHash
	{
		get
		{
			int hash = Opcode;
			for (int i < mCount)
			{
				let operand = ref mOperandArray[i];
				if (!operand.IsDef || !operand.Reg.IsVirtual)
					hash = (hash ^ operand.IdentityHash) &* 0x9E3779B97F4A7C1;
			}
			return hash ^ (hash >> 32);
		}
	}

	/// Whether the instruction has no effect: nobody reads what it defines. units has the physical registers that are live after it;
	/// without them, definitions of physical registers count as read.
	public bool IsDead(LiveRegUnits units)
	{
		let regInfo = RegInfo;
		for (let operand in ref mOperands)
		{
			if (!operand.IsDef)
				continue;
			let register = operand.Reg;
			if (register.IsPhysical)
			{
				if ((units == null) || !units.IsAvailable(register.Physical) || regInfo.IsReserved(register))
					return false;
			}
			else if (register.IsValid && !operand.IsDead)
			{
				for (let user in regInfo.UseInstructionsNoDebug(register))
				{
					if (user != this)
						return false;
				}
			}
		}
		// Much inline assembly does not say all that it does.
		if (IsInlineAsm)
			return false;
		return IsLifetimeMarker || WouldBeTriviallyDead;
	}

	// Registers

	/// The first use that overlaps the register, or -1. Without register information only the register itself counts.
	public int FindUse(Register register, TargetRegisterInfo registerInfo, bool isKill = false)
	{
		for (int i < mCount)
		{
			let operand = ref mOperandArray[i];
			if (!operand.IsUse || !operand.Reg.IsValid)
				continue;
			if (((operand.Reg == register) || ((registerInfo != null) && register.IsValid && registerInfo.Overlap(operand.Reg, register))) &&
				(!isKill || operand.IsKill))
				return i;
		}
		return -1;
	}

	/// The first definition of the register, or with overlap of a part of it, or -1. The latter includes register masks.
	public int FindDef(Register register, TargetRegisterInfo registerInfo, bool isDead = false, bool overlap = false)
	{
		let isPhysical = register.IsPhysical;
		for (int i < mCount)
		{
			let operand = ref mOperandArray[i];
			if (isPhysical && overlap && operand.IsRegMask && operand.Clobbers(register.Physical))
				return i;
			if (!operand.IsDef)
				continue;
			let defined = operand.Reg;
			bool isFound = defined == register;
			if (!isFound && (registerInfo != null) && isPhysical && defined.IsPhysical)
			{
				isFound = overlap ? registerInfo.Overlap(defined.Physical, register.Physical) :
					registerInfo.IsSubRegister(defined.Physical, register.Physical);
			}
			if (isFound && (!isDead || operand.IsDead))
				return i;
		}
		return -1;
	}

	public bool ReadsRegister(Register register, TargetRegisterInfo registerInfo) => FindUse(register, registerInfo) >= 0;
	public bool KillsRegister(Register register, TargetRegisterInfo registerInfo) => FindUse(register, registerInfo, true) >= 0;
	/// Whether the register or a larger one is defined.
	public bool DefinesRegister(Register register, TargetRegisterInfo registerInfo) => FindDef(register, registerInfo) >= 0;
	/// Whether any part of the register changes.
	public bool ModifiesRegister(Register register, TargetRegisterInfo registerInfo) => FindDef(register, registerInfo, false, true) >= 0;
	public bool RegisterDefIsDead(Register register, TargetRegisterInfo registerInfo) => FindDef(register, registerInfo, true) >= 0;
	public bool HasImplicitDef(MCRegister register, TargetRegisterInfo registerInfo)
	{
		for (let implicitDef in mDescriptor.mImplicitDefs)
		{
			if ((implicitDef == register) || ((registerInfo != null) && registerInfo.IsSubRegister(register, implicitDef)))
				return true;
		}
		return false;
	}

	/// A definition of a part reads the rest unless all of the register is defined as well.
	public (bool reads, bool writes) ReadsWritesVirtual(Register register, List<int> operands = null)
	{
		bool partDef = false, fullDef = false, use = false;
		for (int i < mCount)
		{
			let operand = ref mOperandArray[i];
			if (!operand.IsReg || (operand.Reg != register))
				continue;
			if (operands != null)
				operands.Add(i);
			if (operand.IsUse)
				use |= !operand.IsUndef;
			else if ((operand.SubReg != 0) && !operand.IsUndef)
				partDef = true;
			else
				fullDef = true;
		}
		return (use || (partDef && !fullDef), partDef || fullDef);
	}
	public bool ReadsVirtual(Register register) => ReadsWritesVirtual(register).reads;

	public void ClearKillInfo()
	{
		for (int i < mCount)
		{
			if (mOperandArray[i].IsUse)
				mOperandArray[i].IsKill = false;
		}
	}

	public void SubstituteRegister(Register from, Register to, int subIndex, TargetRegisterInfo registerInfo)
	{
		var target = to;
		if (to.IsPhysical && (subIndex != 0))
			target = registerInfo.GetSubReg(to.Physical, subIndex);
		for (int i < mCount)
		{
			var operand = ref mOperandArray[i];
			if (!operand.IsReg || (operand.Reg != from))
				continue;
			if (to.IsPhysical)
				operand.SubstPhysical(target.Physical, registerInfo);
			else
				operand.SubstVirtual(target, subIndex, registerInfo);
		}
	}

	/// The place of the flag for the group of an operand of inline assembly, or -1.
	public int FindInlineAsmFlag(int operand, int* group = null)
	{
		if (operand < InlineAsmFlag.cFirstOperand)
			return -1;
		int number = 0, next;
		for (int i = InlineAsmFlag.cFirstOperand; i < mCount; i = next)
		{
			// The register operands behind the last group have no flag.
			if (!mOperandArray[i].IsImm)
				return -1;
			next = i + 1 + InlineAsmFlag(mOperandArray[i].Imm).mCount;
			if (next > operand)
			{
				if (group != null)
					*group = number;
				return i;
			}
			number++;
		}
		return -1;
	}

	/// Implicit operands that a larger register makes superfluous go, others lose the flag.
	void DropRedundant(List<int> operands, bool isDef)
	{
		for (int i = operands.Count - 1; i >= 0; i--)
		{
			let index = operands[i];
			if (mOperandArray[index].IsImplicit && (!IsInlineAsm || (FindInlineAsmFlag(index) < 0)))
				RemoveOperand(index);
			else if (isDef)
				mOperandArray[index].IsDead = false;
			else
				mOperandArray[index].IsKill = false;
		}
	}

	/// Marks the register as read for the last time. Returns whether it is marked now.
	public bool AddRegisterKilled(Register register, TargetRegisterInfo registerInfo, bool addIfNotFound = false)
	{
		let isPhysical = register.IsPhysical;
		let hasAliases = isPhysical && (registerInfo.Aliases(register.Physical).Length > 1);
		bool isFound = false;
		let superfluous = scope List<int>();
		for (int i < mCount)
		{
			var operand = ref mOperandArray[i];
			if (!operand.IsUse || operand.IsUndef || operand.IsDebug || !operand.Reg.IsValid)
				continue;
			let used = operand.Reg;
			if (used == register)
			{
				if (isFound)
					continue;
				// The redefinition of a tied physical register ends its life.
				if (operand.IsKill || (isPhysical && IsRegTiedToDef(i)))
					return true;
				operand.IsKill = true;
				isFound = true;
			}
			else if (hasAliases && operand.IsKill && used.IsPhysical)
			{
				if (registerInfo.IsSuperRegister(register.Physical, used.Physical))
					return true;
				if (registerInfo.IsSubRegister(register.Physical, used.Physical))
					superfluous.Add(i);
			}
		}
		DropRedundant(superfluous, false);
		if (!isFound && addIfNotFound)
		{
			Add(.Reg(register, .ImplicitKill));
			return true;
		}
		return isFound;
	}

	/// Physical registers include the ones that overlap.
	public void ClearRegisterKills(Register register, TargetRegisterInfo registerInfo)
	{
		for (int i < mCount)
		{
			var operand = ref mOperandArray[i];
			if (operand.IsKill && operand.IsReg &&
				((operand.Reg == register) || ((registerInfo != null) && registerInfo.Overlap(register, operand.Reg))))
				operand.IsKill = false;
		}
	}

	/// Marks the definition of the register as unused. Returns whether it is marked now.
	public bool AddRegisterDead(Register register, TargetRegisterInfo registerInfo, bool addIfNotFound = false)
	{
		let hasAliases = register.IsPhysical && (registerInfo.Aliases(register.Physical).Length > 1);
		bool isFound = false;
		let superfluous = scope List<int>();
		for (int i < mCount)
		{
			var operand = ref mOperandArray[i];
			if (!operand.IsDef || !operand.Reg.IsValid)
				continue;
			let defined = operand.Reg;
			if (defined == register)
			{
				operand.IsDead = true;
				isFound = true;
			}
			else if (hasAliases && operand.IsDead && defined.IsPhysical)
			{
				if (registerInfo.IsSuperRegister(register.Physical, defined.Physical))
					return true;
				if (registerInfo.IsSubRegister(register.Physical, defined.Physical))
					superfluous.Add(i);
			}
		}
		DropRedundant(superfluous, true);
		if (isFound || !addIfNotFound)
			return isFound;
		Add(.Reg(register, .ImplicitDefine | .Dead));
		return true;
	}

	public void ClearRegisterDeads(Register register)
	{
		for (int i < mCount)
		{
			if (mOperandArray[i].IsDef && (mOperandArray[i].Reg == register))
				mOperandArray[i].IsDead = false;
		}
	}

	public void SetDefReadUndef(Register register, bool isUndef = true)
	{
		for (int i < mCount)
		{
			if (mOperandArray[i].IsDef && (mOperandArray[i].Reg == register) && (mOperandArray[i].SubReg != 0))
				mOperandArray[i].IsUndef = isUndef;
		}
	}

	/// Lets debug values that refer to the register that this instruction defines refer to another one.
	public void ChangeDebugValues(Register register)
	{
		if (!this[0].IsReg)
			return;
		let old = this[0].Reg;
		let uses = scope List<MachineOperand*>();
		for (let use in RegInfo.Uses(old))
		{
			if (use.mParent.IsDebugValue)
				uses.Add(use);
		}
		for (let use in uses)
			use.Reg = register;
	}

	/// Adds an implicit definition unless there is one.
	public void AddRegisterDefined(Register register, TargetRegisterInfo registerInfo)
	{
		if (register.IsPhysical)
		{
			if (FindDef(register, registerInfo) >= 0)
				return;
		}
		else
		{
			for (int i < mCount)
			{
				if (mOperandArray[i].IsDef && (mOperandArray[i].Reg == register) && (mOperandArray[i].SubReg == 0))
					return;
			}
		}
		Add(.Implicit(register, true));
	}

	/// Of the definitions of physical registers only those that overlap the list are used later.
	public void SetPhysRegsDeadExcept(Span<Register> used, TargetRegisterInfo registerInfo)
	{
		bool hasMask = false;
		for (int i < mCount)
		{
			var operand = ref mOperandArray[i];
			hasMask |= operand.IsRegMask;
			if (!operand.IsDef || !operand.Reg.IsPhysical)
				continue;
			bool isUsed = false;
			for (let register in used)
				isUsed |= registerInfo.Overlap(register, operand.Reg);
			if (!isUsed)
				operand.IsDead = true;
		}
		// The mask has no operand for what is used.
		if (hasMask)
		{
			for (let register in used)
				AddRegisterDefined(register, registerInfo);
		}
	}

	/// The class that the opcode or the constraint of inline assembly demands of an operand, or null.
	public TargetRegisterClass GetClassConstraint(int index, TargetInstrInfo instrInfo, TargetRegisterInfo registerInfo)
	{
		if (!IsInlineAsm)
			return instrInfo.GetRegClass(mDescriptor, index);
		if (!this[index].IsReg)
			return null;
		let def = GetTiedDef(index);
		let flagIndex = FindInlineAsmFlag((def >= 0) ? def : index);
		if (flagIndex < 0)
			return null;
		let flag = InlineAsmFlag(mOperandArray[flagIndex].Imm);
		if (flag.IsReg && (flag.RegClass >= 0))
			return registerInfo.GetRegClass(flag.RegClass);
		// The registers of an address are pointers.
		return flag.IsMem ? registerInfo.GetPointerRegClass() : null;
	}

	/// The largest sub-class that an operand allows, or null.
	public TargetRegisterClass GetClassConstraintEffect(int index, TargetRegisterClass regClass, TargetInstrInfo instrInfo, TargetRegisterInfo registerInfo)
	{
		let wanted = GetClassConstraint(index, instrInfo, registerInfo);
		let subIndex = this[index].SubReg;
		if (subIndex != 0)
			return (wanted != null) ? registerInfo.GetMatchingSuperRegClass(regClass, wanted, subIndex) : registerInfo.GetSubClassWithSubReg(regClass, subIndex);
		return (wanted != null) ? registerInfo.GetCommonSubClass(regClass, wanted) : regClass;
	}

	/// The same for all operands with the register.
	public TargetRegisterClass GetClassConstraintEffect(Register register, TargetRegisterClass regClass, TargetInstrInfo instrInfo,
		TargetRegisterInfo registerInfo, bool exploreBundle = false)
	{
		var result = regClass;
		var inst = exploreBundle ? BundleStart : this;
		while (true)
		{
			for (int i = 0; (i < inst.mCount) && (result != null); i++)
			{
				if (inst.mOperandArray[i].IsReg && (inst.mOperandArray[i].Reg == register))
					result = inst.GetClassConstraintEffect(i, result, instrInfo, registerInfo);
			}
			if (!exploreBundle || !inst.IsBundledWithSucc || (result == null))
				return result;
			inst = inst.mNext;
		}
	}

	// What may be moved or removed

	/// Whether the instruction can change its place. sawStore tells whether there was a store on the way, and is set if this may be one.
	public bool IsSafeToMove(ref bool sawStore)
	{
		if (MayStore || IsCall || IsPHI || (MayLoad && HasOrderedMemoryRef))
		{
			sawStore = true;
			return false;
		}
		if (IsPosition || IsDebugInstr || IsTerminator || IsJumpTableDebugInfo || MayRaiseFPException || Has(.UnmodeledSideEffects) || IsInlineAsm)
			return false;
		return !MayLoad || IsDereferenceableInvariantLoad || !sawStore;
	}

	/// Whether the instruction can go if nobody uses what it defines.
	public bool WouldBeTriviallyDead
	{
		get
		{
			if ((Opcode == TargetOpcode.LOCAL_ESCAPE) || IsFakeUse || IsLifetimeMarker)
				return false;
			bool sawStore = false;
			return IsPHI || IsSafeToMove(ref sawStore);
		}
	}

	/// Whether an access must keep its place relative to others.
	public bool HasOrderedMemoryRef
	{
		get
		{
			if (!MayStore && !MayLoad && !IsCall && !HasUnmodeledSideEffects)
				return false;
			for (let memory in mMemory)
			{
				if (!memory.IsUnordered)
					return true;
			}
			return mMemory.IsEmpty;
		}
	}

	/// Whether the instruction loads something that never changes from a place that can always be read.
	public bool IsDereferenceableInvariantLoad
	{
		get
		{
			if (!MayLoad || mMemory.IsEmpty)
				return false;
			for (let memory in mMemory)
			{
				if (!memory.IsUnordered || memory.IsStore)
					return false;
				if ((memory.IsInvariant && memory.IsDereferenceable) || ((memory.PseudoValue != null) && memory.PseudoValue.IsConstant(Func)))
					continue;
				return false;
			}
			return true;
		}
	}

	/// The register if all values of a phi are the same.
	public Register ConstantValuePHI
	{
		get
		{
			if (!IsPHI)
				return .None;
			for (int i = 3; i < mCount; i += 2)
			{
				if (mOperandArray[i].Reg != mOperandArray[1].Reg)
					return .None;
			}
			return mOperandArray[1].Reg;
		}
	}

	public bool IsLoadFoldBarrier => MayStore || IsCall || (HasUnmodeledSideEffects && !IsPseudoProbe);

	public bool AllDefsAreDead
	{
		get
		{
			for (int i < mCount)
			{
				if (mOperandArray[i].IsDef && !mOperandArray[i].IsDead)
					return false;
			}
			return true;
		}
	}

	public bool AllImplicitDefsAreDead
	{
		get
		{
			for (int i = NumExplicitOperands; i < mCount; i++)
			{
				if (mOperandArray[i].IsDef && !mOperandArray[i].IsDead)
					return false;
			}
			return true;
		}
	}

	static bool HaveAlias(MachineFunction func, AAQuery aa, bool useTBAA, MachineMemOperand a, MachineMemOperand b)
	{
		let offsetA = a.Offset, offsetB = b.Offset;
		let minOffset = Math.Min(offsetA, offsetB);
		let sizeA = a.Size, sizeB = b.Size;
		bool isSame = (a.Value != null) && (a.Value == b.Value);
		if (!isSame)
		{
			let pseudoA = a.PseudoValue, pseudoB = b.PseudoValue;
			if (((pseudoA != null) && (b.Value != null) && !pseudoA.MayAlias(func)) || ((pseudoB != null) && (a.Value != null) && !pseudoB.MayAlias(func)))
				return false;
			isSame = (pseudoA != null) && (pseudoA == pseudoB);
		}
		if (isSame && !sizeA.IsScalable && !sizeB.IsScalable)
		{
			if (!sizeA.HasValue || !sizeB.HasValue)
				return true;
			let lowSize = (int64)((minOffset == offsetA) ? sizeA.Value : sizeB.Value);
			return minOffset + lowSize > Math.Max(offsetA, offsetB);
		}
		if ((aa == null) || (a.Value == null) || (b.Value == null) || (sizeA.IsScalable && (offsetA > 0)) || (sizeB.IsScalable && (offsetB > 0)))
			return true;
		LocationSize Extend(LocationSize size, int64 offset) =>
			(size.IsScalable || !size.HasValue) ? size : .Precise(size.Value + (uint64)(offset - minOffset));
		return !aa.IsNoAlias(.(a.Value, Extend(sizeA, offsetA), useTBAA ? a.mAAInfo : default), .(b.Value, Extend(sizeB, offsetB), useTBAA ? b.mAAInfo : default));
	}

	/// Whether the instructions may access the same memory and one of them writes it. The alias analysis may be null.
	public bool MayAlias(AAQuery aa, MachineInstr other, bool useTBAA)
	{
		if (IsCall || other.IsCall)
			return true;
		if ((!MayStore && !other.MayStore) || !MayLoadOrStore || !other.MayLoadOrStore)
			return false;
		let instrInfo = Func.mInstrInfo;
		if (instrInfo.AreMemAccessesTriviallyDisjoint(this, other))
			return false;
		if (mMemory.IsEmpty || other.mMemory.IsEmpty || (mMemory.Length * other.mMemory.Length > instrInfo.MemOperandAACheckLimit))
			return true;
		for (let a in mMemory)
		{
			for (let b in other.mMemory)
			{
				if ((a.IsStore || b.IsStore) && HaveAlias(Func, aa, useTBAA, a, b))
					return true;
			}
		}
		return false;
	}

	// Place

	/// Takes the instruction, with its whole bundle, out of its block and deletes it.
	public void Erase() => mParent.Erase(this);
	/// The same for this instruction only.
	public void EraseFromBundle() => mParent.EraseFromBundle(this);
	/// Afterwards the instruction belongs to the caller.
	public MachineInstr RemoveFromParent()
	{
		mParent.Remove(this);
		return this;
	}
	public void MoveBefore(MachineInstr position) => position.mParent.Splice(position, mParent, this, NextBundle);
	/// Behind the whole bundle of the position.
	public void MoveAfter(MachineInstr position) => position.mParent.Splice(position.NextBundle, mParent, this, NextBundle);
}

/// Compares instructions without the virtual registers that they define.
struct MachineInstrExpression : IHashable
{
	public MachineInstr mInst;

	public this(MachineInstr inst)
	{
		mInst = inst;
	}

	public int GetHashCode() => mInst.ExpressionHash;
	public static bool operator==(Self a, Self b) => (a.mInst == b.mInst) || a.mInst.IsIdenticalTo(b.mInst, .IgnoreVirtualDefs);
}
