// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/TargetRegisterInfo.h and llvm/lib/CodeGen/TargetRegisterInfo.cpp
using System;
using System.Collections;

namespace BeefLLVM.MC
{
	/// Classes whose registers have a part, named by an index, in another class.
	struct SuperRegClasses
	{
		/// 0 for the registers themselves.
		public int mIndex;
		public Span<uint64> mClasses;
	}

	/// What the code generator knows about a class (upstream's TargetRegisterClass).
	extension MCRegisterClass
	{
		/// One bit per class. Classes contain themselves.
		public Span<uint64> mSubClassMask;
		/// Starts with the sub-classes.
		public Span<SuperRegClasses> mSuperRegClasses;
		/// All parts that registers of the class can have.
		public uint64 mLaneMask;
		public uint8 mAllocationPriority;
		public bool mGlobalPriority;
		/// There is a way to cover some of the parts with sub-registers that do not overlap.
		public bool mHasDisjunctSubRegs;
		public bool mCoveredBySubRegs;
		/// Numbers of the classes that contain this one, smallest number first.
		public Span<uint16> mSuperClasses;
		public Span<uint16> mAlternativeOrder;
		public OrderCondition mAlternativeOrderCondition;
		/// By sub-register index: number of the largest sub-class whose registers all have such a part plus one, or 0.
		public Span<uint16> mSubClassWithSubReg;
		/// By sub-register index: number of the class that the parts are in plus one, or 0.
		public Span<uint16> mSubRegClass;
		/// How much pressure a register makes, and the total for the class.
		public int32 mPressureWeight;
		public int32 mPressureLimit;
		public Span<uint16> mPressureSets;

		public enum OrderCondition : uint8
		{
			case Never, In64BitMode, Reversed;
		}

		public int Count => mRegisters.Length;
		public bool HasSubClassEq(MCRegisterClass other) => ((mSubClassMask[other.mID >> 6] >> (other.mID & 63)) & 1) != 0;
		public bool HasSubClass(MCRegisterClass other) => (other != this) && HasSubClassEq(other);
		public bool HasSuperClassEq(MCRegisterClass other) => other.HasSubClassEq(this);
		public bool HasSuperClass(MCRegisterClass other) => other.HasSubClass(this);
		public bool Contains(MCRegister a, MCRegister b) => Contains(a) && Contains(b);

		/// The order in which to try the registers, before the target removes some.
		public Span<MCRegister> GetRawAllocationOrder(bool reversed = false)
		{
			switch (mAlternativeOrderCondition)
			{
			case .Never: return mRegisters;
			case .In64BitMode: return mAlternativeOrder;
			case .Reversed: return reversed ? mAlternativeOrder : mRegisters;
			}
		}
	}
}

namespace BeefLLVM.CodeGen
{
	using BeefLLVM.ADT;
	using BeefLLVM.MC;

	typealias TargetRegisterClass = MCRegisterClass;
	/// Number of a register unit. Registers overlap exactly if they have a unit in common.
	typealias MCRegUnit = uint16;

	struct RegUnitLanes
	{
		public MCRegUnit mUnit;
		/// The parts of the register that contain the unit.
		public LaneBitmask mLanes;
	}

	struct PressureSet
	{
		public StringView mName;
		public int32 mLimit;
	}

	/// The registers of a target with everything that the code generator asks about them.
	abstract class TargetRegisterInfo : MCRegisterInfo
	{
		struct RegisterExtra
		{
			/// In upstream's order. The indices belong to the sub-registers.
			public Span<MCRegister> mSubRegs;
			public Span<uint16> mSubIndices;
			public Span<MCRegister> mSuperRegs;
			public Span<RegUnitLanes> mUnits;
			/// Units of all parts that no register stands for by itself.
			public bool mIsArtificial;
			public bool mIsAllocatable;
			public uint8 mCost;
			public Span<MCRegister> mAliases;
		}

		struct IndexExtra
		{
			public LaneBitmask mLanes;
			public int32 mRotation;
			public Span<uint16> mComposed;
		}

		BumpAllocator mTables = new .() ~ delete _;
		List<RegisterExtra> mExtras = new .() ~ delete _;
		List<IndexExtra> mIndices = new .() ~ delete _;
		List<Span<MCRegister>> mUnitRoots = new .() ~ delete _;
		List<Span<uint16>> mUnitPressureSets = new .() ~ delete _;
		List<PressureSet> mPressureSets = new .() ~ delete _;
		/// The masks and the lists of callee-saved registers by name.
		List<(StringView mName, uint8* mMask)> mMasks = new .() ~ delete _;
		Dictionary<StringView, Span<MCRegister>> mSaveLists = new .() ~ delete _;
		/// Bytes that a register mask has.
		public readonly int MaskSize;

		/// The first text is that of MCRegisterInfo. The second one, described in scripts/gen/x86_target_registers.py, refers to it.
		public this(StringView text, StringView targetText, MCRegister raRegister, int dwarfFlavour = 0) : base(text, raRegister, dwarfFlavour)
		{
			MaskSize = (NumRegisters + 31) / 32 * 4;
			mIndices.Add(.() { mLanes = LaneBitmask.MaxValue });
			let fields = scope List<StringView>();
			int classNumber = 0;
			for (let line in targetText.Split('\n', .RemoveEmptyEntries))
			{
				fields.Clear();
				for (let field in line.Split(' '))
					fields.Add(field);
				switch (fields[0])
				{
				case "X": mIndices.Add(.() { mLanes = ParseHex(fields[1]), mRotation = (.)Parse(fields[2]), mComposed = ParseList(fields[3]) });
				case "R":
					let units = ParseList(fields[4]);
					let lanes = new:mTables RegUnitLanes[units.Length]*;
					if (!units.IsEmpty)
					{
						for (let mask in fields[5].Split(','))
							lanes[@mask.MatchIndex] = .() { mUnit = units[@mask.MatchIndex], mLanes = ParseHex(mask) };
					}
					mExtras.Add(.() { mSubRegs = ParseList(fields[1]), mSubIndices = ParseList(fields[2]), mSuperRegs = ParseList(fields[3]),
						mUnits = .(lanes, units.Length), mIsArtificial = fields[6] == "1", mCost = (.)Parse(fields[7]), mIsAllocatable = fields[8] == "1" });
				case "U": mUnitRoots.Add(ParseList(fields[1]));
				case "U*":
					for (int i = 1; i < fields.Count; i++)
						mUnitPressureSets.Add(ParseList(fields[i]));
				case "C": ReadClass(GetRegClass(classNumber++), fields);
				case "P": mPressureSets.Add(.() { mName = fields[1], mLimit = (.)Parse(fields[2]) });
				case "M":
					let mask = new:mTables uint8[MaskSize]*;
					Internal.MemSet(mask, 0, MaskSize);
					for (let register in ParseList(fields[2]))
						mask[register >> 3] |= (uint8)(1 << (register & 7));
					mMasks.Add((fields[1], mask));
				case "S": mSaveLists[fields[1]] = ParseList(fields[2]);
				default: Runtime.FatalError("malformed table of target registers");
				}
			}
			ComputeAliases();
		}

		static int Parse(StringView text) => (int)int32.Parse(text).Get();
		static uint64 ParseHex(StringView text) => uint64.Parse(text, .HexNumber).Get();

		Span<uint16> ParseList(StringView text)
		{
			if (text == "-")
				return .();
			int count = 1;
			for (let c in text.RawChars)
				count += (c == ',') ? 1 : 0;
			let result = new:mTables uint16[count]*;
			for (let item in text.Split(','))
				result[@item.MatchIndex] = (.)Parse(item);
			return .(result, count);
		}

		Span<uint64> ParseClasses(StringView text)
		{
			let words = (NumRegClasses + 63) / 64;
			let result = new:mTables uint64[words]*;
			Internal.MemSet(result, 0, words * 8);
			for (let number in ParseList(text))
				result[number >> 6] |= 1UL << (number & 63);
			return .(result, words);
		}

		void ReadClass(MCRegisterClass regClass, List<StringView> fields)
		{
			let groups = scope List<SuperRegClasses>();
			groups.Add(.() { mClasses = ParseClasses(fields[1]) });
			if (fields[2] != "-")
			{
				for (let group in fields[2].Split(';'))
				{
					let colon = group.IndexOf(':');
					groups.Add(.() { mIndex = Parse(group.Substring(0, colon)), mClasses = ParseClasses(group.Substring(colon + 1)) });
				}
			}
			regClass.mSubClassMask = groups[0].mClasses;
			let supers = new:mTables SuperRegClasses[groups.Count]*;
			groups.CopyTo(.(supers, groups.Count));
			regClass.mSuperRegClasses = .(supers, groups.Count);
			regClass.mLaneMask = ParseHex(fields[3]);
			regClass.mAllocationPriority = (.)Parse(fields[4]);
			regClass.mGlobalPriority = fields[5] == "1";
			regClass.mHasDisjunctSubRegs = fields[6] == "1";
			regClass.mCoveredBySubRegs = fields[7] == "1";
			regClass.mSuperClasses = ParseList(fields[8]);
			regClass.mAlternativeOrder = ParseList(fields[9]);
			switch (fields[10])
			{
			case "64bit": regClass.mAlternativeOrderCondition = .In64BitMode;
			case "reversed": regClass.mAlternativeOrderCondition = .Reversed;
			}
			regClass.mSubClassWithSubReg = ParseList(fields[11]);
			regClass.mSubRegClass = ParseList(fields[12]);
			regClass.mPressureWeight = (.)Parse(fields[13]);
			regClass.mPressureLimit = (.)Parse(fields[14]);
			regClass.mPressureSets = ParseList(fields[15]);
		}

		/// In the order of upstream's MCRegAliasIterator, on which the order of live registers depends: by number, but the register itself is the last one.
		void ComputeAliases()
		{
			let aliases = scope List<MCRegister>();
			for (int register < mExtras.Count)
			{
				var extra = ref mExtras[register];
				aliases.Clear();
				for (let unit in extra.mUnits)
				{
					for (let root in mUnitRoots[unit.mUnit])
					{
						if (!aliases.Contains(root))
							aliases.Add(root);
						for (let outer in mExtras[root].mSuperRegs)
						{
							if (!aliases.Contains(outer))
								aliases.Add(outer);
						}
					}
				}
				aliases.Sort();
				if (aliases.Remove((.)register))
					aliases.Add((.)register);
				let copy = new:mTables MCRegister[aliases.Count]*;
				if (!aliases.IsEmpty)
					aliases.CopyTo(.(copy, aliases.Count));
				extra.mAliases = .(copy, aliases.Count);
			}
		}

		// Registers

		public int NumRegUnits => mUnitRoots.Count;
		public Span<RegUnitLanes> GetUnits(MCRegister register) => mExtras[register].mUnits;
		public bool HasUnit(MCRegister register, MCRegUnit unit)
		{
			for (let part in GetUnits(register))
			{
				if (part.mUnit == unit)
					return true;
			}
			return false;
		}
		/// The outermost registers that consist of the unit only.
		public Span<MCRegister> GetUnitRoots(MCRegUnit unit) => mUnitRoots[unit];
		/// The parts of a register without itself, large ones first.
		public Span<MCRegister> SubRegs(MCRegister register) => mExtras[register].mSubRegs;
		/// The registers around one without itself, small ones first.
		public Span<MCRegister> SuperRegs(MCRegister register) => mExtras[register].mSuperRegs;
		/// All registers that share a unit with this one, which is among them.
		public Span<MCRegister> Aliases(MCRegister register) => mExtras[register].mAliases;
		public bool IsArtificial(MCRegister register) => mExtras[register].mIsArtificial;
		public bool IsArtificialUnit(MCRegUnit unit)
		{
			for (let root in mUnitRoots[unit])
			{
				if (IsArtificial(root))
					return true;
			}
			return false;
		}
		/// Extra cost of the first use, for example because of a longer encoding.
		public int GetCostPerUse(MCRegister register) => mExtras[register].mCost;
		public bool IsInAllocatableClass(MCRegister register) => mExtras[register].mIsAllocatable;

		/// Whether b is a part of a.
		public bool IsSubRegister(MCRegister a, MCRegister b)
		{
			for (let part in SubRegs(a))
			{
				if (part == b)
					return true;
			}
			return false;
		}
		public bool IsSuperRegister(MCRegister a, MCRegister b) => IsSubRegister(b, a);
		public bool IsSubRegisterEq(MCRegister a, MCRegister b) => (a == b) || IsSubRegister(a, b);
		public bool IsSuperRegisterEq(MCRegister a, MCRegister b) => (a == b) || IsSubRegister(b, a);
		public bool IsSuperOrSubRegisterEq(MCRegister a, MCRegister b) => IsSubRegisterEq(a, b) || IsSubRegister(b, a);

		/// Whether the registers share a unit.
		public bool Overlap(MCRegister a, MCRegister b)
		{
			if (a == b)
				return a != 0;
			// The units are sorted.
			let unitsA = mExtras[a].mUnits, unitsB = mExtras[b].mUnits;
			for (let unitA in unitsA)
			{
				for (let unitB in unitsB)
				{
					if (unitA.mUnit == unitB.mUnit)
						return true;
				}
			}
			return false;
		}
		public bool Overlap(Register a, Register b) => (a == b) || (a.IsPhysical && b.IsPhysical && Overlap(a.Physical, b.Physical));

		public void MarkSuperRegs(BitVector set, MCRegister register)
		{
			set.Add(register);
			for (let outer in SuperRegs(register))
				set.Add(outer);
		}

		// Parts of registers

		/// Indices are from 1 to NumSubRegIndices - 1.
		/// Calls func for each part of a register with its index.
	public void ForEachSubReg(MCRegister register, delegate void(MCRegister part, int index) func)
	{
		let extra = mExtras[register];
		for (int i < extra.mSubRegs.Length)
			func(extra.mSubRegs[i], extra.mSubIndices[i]);
	}

	public int NumSubRegIndices => mIndices.Count;
		public LaneBitmask GetLaneMask(int subIndex) => mIndices[subIndex].mLanes;
		public StringView GetSubRegIndexName(int subIndex) => GetSubRegIndexInfo(subIndex).mName;
		/// The index with a name in lower or upper case, or 0.
		public int FindSubRegIndex(StringView name)
		{
			for (int i = 1; i < mIndices.Count; i++)
			{
				if (GetSubRegIndexName(i).Equals(name, true))
					return i;
			}
			return 0;
		}

		/// The index of a part b of part a, or 0 if there is none.
		public int ComposeSubRegIndices(int a, int b)
		{
			if (a == 0)
				return b;
			if (b == 0)
				return a;
			return mIndices[a].mComposed[b - 1];
		}

		/// The index of the part b in part a, given both as indices of the whole register, or 0.
		public int ReverseComposeSubRegIndices(int a, int b)
		{
			if (a == 0)
				return b;
			if (b == 0)
				return a;
			return mIndices[a].mComposed.IndexOf((uint16)b) + 1;
		}

		/// The lanes that a mask of a part means in the whole register.
		public LaneBitmask ComposeLaneMask(int subIndex, LaneBitmask lanes)
		{
			if (subIndex == 0)
				return lanes;
			let shift = mIndices[subIndex].mRotation;
			return (shift == 0) ? lanes : ((lanes << shift) | (lanes >> (64 - shift)));
		}

		/// The lanes of the part that belong to a mask of the whole register.
		public LaneBitmask ReverseComposeLaneMask(int subIndex, LaneBitmask lanes)
		{
			if (subIndex == 0)
				return lanes;
			let index = mIndices[subIndex];
			let masked = lanes & index.mLanes;
			return (index.mRotation == 0) ? masked : ((masked >> index.mRotation) | (masked << (64 - index.mRotation)));
		}

		/// Indices that together name exactly the lanes, if there are any.
		public bool GetCoveringSubRegIndices(TargetRegisterClass regClass, LaneBitmask lanes, List<int> indices)
		{
			let possible = scope List<int>();
			int Best(LaneBitmask left)
			{
				int best = 0, bestCover = 0;
				for (int i = 1; i < mIndices.Count; i++)
				{
					if (GetSubClassWithSubReg(regClass, i) != regClass)
						continue;
					let mask = mIndices[i].mLanes;
					if (mask == left)
						return i;
					if ((mask & ~left) != 0)
						continue;
					let cover = BeefLLVM.Support.MathExtras.PopCount(mask);
					if (cover > bestCover)
					{
						bestCover = cover;
						best = i;
					}
				}
				return best;
			}
			var left = lanes;
			repeat
			{
				let index = Best(left);
				if (index == 0)
					return false;
				indices.Add(index);
				left &= ~mIndices[index].mLanes;
			}
			while (left != 0);
			return true;
		}

		// Classes

		TargetRegisterClass FirstCommonClass(Span<uint64> a, Span<uint64> b)
		{
			for (int i < a.Length)
			{
				let common = a[i] & b[i];
				if (common != 0)
					return GetRegClass(i * 64 + BeefLLVM.Support.MathExtras.CountTrailingZeros(common));
			}
			return null;
		}

		/// The largest class that is in both.
		public TargetRegisterClass GetCommonSubClass(TargetRegisterClass a, TargetRegisterClass b)
		{
			if (a == b)
				return a;
			return ((a == null) || (b == null)) ? null : FirstCommonClass(a.mSubClassMask, b.mSubClassMask);
		}

		/// The largest sub-class of a whose registers have a part, named by the index, in b.
		public virtual TargetRegisterClass GetMatchingSuperRegClass(TargetRegisterClass a, TargetRegisterClass b, int subIndex)
		{
			for (let supers in b.mSuperRegClasses)
			{
				if ((supers.mIndex == subIndex) && (subIndex != 0))
					return FirstCommonClass(supers.mClasses, a.mSubClassMask);
			}
			return null;
		}

		/// The largest sub-class whose registers all have such a part.
		public virtual TargetRegisterClass GetSubClassWithSubReg(TargetRegisterClass regClass, int subIndex)
		{
			if (subIndex == 0)
				return regClass;
			let number = regClass.mSubClassWithSubReg[subIndex - 1];
			return (number != 0) ? GetRegClass(number - 1) : null;
		}

		/// The class that such parts of the registers are in.
		public TargetRegisterClass GetSubRegisterClass(TargetRegisterClass regClass, int subIndex)
		{
			if (subIndex == 0)
				return regClass;
			let number = regClass.mSubRegClass[subIndex - 1];
			return (number != 0) ? GetRegClass(number - 1) : null;
		}

		/// A class of registers that have a part in a and the same part in b. The indices returned lead to registers of a and b.
		public TargetRegisterClass GetCommonSuperRegClass(TargetRegisterClass a, int subA, TargetRegisterClass b, int subB, out int preA, out int preB)
		{
			preA = preB = 0;
			TargetRegisterClass large = a, small = b;
			int subLarge = subA, subSmall = subB;
			let isSwapped = a.mRegSize < b.mRegSize;
			if (isSwapped)
			{
				Swap!(large, small);
				Swap!(subLarge, subSmall);
			}
			TargetRegisterClass best = null;
			int preLarge = 0, preSmall = 0;
			search: for (let groupA in large.mSuperRegClasses)
			{
				let finalA = ComposeSubRegIndices(groupA.mIndex, subLarge);
				for (let groupB in small.mSuperRegClasses)
				{
					let common = FirstCommonClass(groupA.mClasses, groupB.mClasses);
					if ((common == null) || (common.mRegSize < large.mRegSize) || (ComposeSubRegIndices(groupB.mIndex, subSmall) != finalA) ||
						((best != null) && (common.mRegSize >= best.mRegSize)))
						continue;
					best = common;
					preLarge = groupA.mIndex;
					preSmall = groupB.mIndex;
					if (best.mRegSize == large.mRegSize)
						break search;
				}
			}
			preA = isSwapped ? preSmall : preLarge;
			preB = isSwapped ? preLarge : preSmall;
			return best;
		}

		/// A class that both sides of a copy could be in.
		public TargetRegisterClass FindCommonRegClass(TargetRegisterClass a, int subA, TargetRegisterClass b, int subB)
		{
			if ((a == b) && (subA == subB))
				return a;
			if ((subA != 0) && (subB != 0))
				return GetCommonSuperRegClass(b, subB, a, subA, ?, ?);
			if (subB != 0)
				return GetMatchingSuperRegClass(b, a, subB);
			if (subA != 0)
				return GetMatchingSuperRegClass(a, b, subA);
			return GetCommonSubClass(a, b);
		}

		public TargetRegisterClass GetAllocatableClass(TargetRegisterClass regClass)
		{
			if ((regClass == null) || regClass.mAllocatable)
				return regClass;
			for (int i < NumRegClasses)
			{
				let sub = GetRegClass(i);
				if (sub.mAllocatable && regClass.HasSubClassEq(sub))
					return sub;
			}
			return null;
		}

		/// The smallest class with a register, of those that can hold a type if one is given.
		public TargetRegisterClass GetMinimalClass(MCRegister register, MVT type = .Other) => GetMinimalClass(register, register, type);
		/// The same for two registers.
		public TargetRegisterClass GetMinimalClass(MCRegister a, MCRegister b, MVT type = .Other)
		{
			TargetRegisterClass best = null;
			for (int i < NumRegClasses)
			{
				let candidate = GetRegClass(i);
				if (candidate.Contains(a) && candidate.Contains(b) && ((best == null) || best.HasSubClass(candidate)) &&
					((type == .Other) || HasType(candidate, type)))
					best = candidate;
			}
			return best;
		}

		public static bool HasType(TargetRegisterClass regClass, MVT type)
		{
			let name = scope String();
			type.ToString(name);
			for (let known in regClass.mTypes)
			{
				if (known == name)
					return true;
			}
			return false;
		}

		public TargetRegisterClass FindRegClass(StringView name)
		{
			for (int i < NumRegClasses)
			{
				if (GetRegClass(i).mName.Equals(name, true))
					return GetRegClass(i);
			}
			return null;
		}

		// Register pressure

		public StringView GetPressureSetName(int number) => mPressureSets[number].mName;
		public int NumPressureSets => mPressureSets.Count;
		public int GetPressureSetLimit(int number) => mPressureSets[number].mLimit;
		public Span<uint16> GetUnitPressureSets(MCRegUnit unit) => mUnitPressureSets[unit];

		// Masks

		public int NumMasks => mMasks.Count;
		public (StringView mName, uint8* mMask) GetMask(int number) => mMasks[number];
		/// The mask with a name in lower or upper case, or null.
		public uint8* FindMask(StringView name)
		{
			for (let (known, mask) in mMasks)
			{
				if (known.Equals(name, true))
					return mask;
			}
			return null;
		}
		protected Span<MCRegister> GetSaveList(StringView name) => mSaveLists[name];
		/// Whether everything that the first mask preserves is preserved by the second one.
		public bool IsMaskSubset(uint8* a, uint8* b)
		{
			for (int i < MaskSize)
			{
				if ((a[i] & ~b[i]) != 0)
					return false;
			}
			return true;
		}

		// Decisions of the target

		/// Registers that must not be allocated.
		public abstract void GetReservedRegs(MachineFunction func, BitVector reserved);
		/// In the order to save them.
		public abstract Span<MCRegister> GetCalleeSavedRegs(MachineFunction func);
		/// The registers that functions save even if their callers know which ones they change.
		public virtual Span<MCRegister> GetIPRACalleeSavedRegs(MachineFunction func) => default;
		/// Null if nothing is known.
		public abstract uint8* GetCallPreservedMask(MachineFunction func, uint32 callingConv);
		public virtual uint8* NoPreservedMask => null;
		/// What the epilogue must preserve although no callee-saved register needs it.
		public virtual bool IsArgumentRegister(MachineFunction func, MCRegister register) => false;
		public virtual bool IsFixedRegister(MachineFunction func, MCRegister register) => false;
		/// The registers in which a landing pad gets the exception and its type, or 0.
		public virtual MCRegister GetExceptionPointer(BeefLLVM.IR.IRFunction func) => 0;
		public virtual MCRegister GetExceptionSelector(BeefLLVM.IR.IRFunction func) => 0;
		/// Whether definitions of the register decide if it is the same throughout a loop.
		public virtual bool ShouldAnalyzePhysRegInLoops(MCRegister register) => false;
		public virtual bool IsConstantPhysReg(MCRegister register) => false;
		public virtual bool IsCallerPreservedPhysReg(MCRegister register, MachineFunction func) => false;
		public virtual bool IsGeneralPurposeRegister(MachineFunction func, MCRegister register) => false;
		public virtual bool IsGeneralPurposeClass(TargetRegisterClass regClass) => false;
		public abstract TargetRegisterClass GetPointerRegClass(int kind = 0);
		public virtual TargetRegisterClass GetCrossCopyRegClass(TargetRegisterClass regClass) => regClass;
		public virtual TargetRegisterClass GetLargestLegalSuperClass(TargetRegisterClass regClass, MachineFunction func) => regClass;
		public virtual int GetRegPressureLimit(TargetRegisterClass regClass, MachineFunction func) => 0;
		public virtual int GetNumSupportedRegs(MachineFunction func) => NumRegisters;
		public abstract MCRegister GetFrameRegister(MachineFunction func);
		/// Replaces a frame index operand, or the instruction. adjustment is how far calls have moved the stack pointer down.
		public abstract void EliminateFrameIndex(MachineInstr inst, int64 adjustment, int index);
		/// Removes registers that nobody has to preserve at a patch point.
		public virtual void AdjustStackMapLiveOutMask(uint8* mask)
		{
		}
		public virtual bool HasBasePointer(MachineFunction func) => false;
		public virtual bool CanRealignStack(MachineFunction func) => func.mFrame.mIsStackRealignable;
		public virtual bool ShouldRealignStack(MachineFunction func) => func.mFrame.ShouldRealignStack;
		public bool HasStackRealignment(MachineFunction func) => ShouldRealignStack(func) && CanRealignStack(func);
		/// Finds registers of the order that would save instructions. Returns whether only these can be used.
		public virtual bool GetAllocationHints(Register register, Span<MCRegister> order, List<MCRegister> result, MachineFunction func, VirtRegMap map,
			LiveRegMatrix matrix)
		{
			let hints = func.mRegInfo.GetHints(register);
			if (hints.mRegisters == null)
				return false;
			// The first one of another type is for the target.
			for (int i = (hints.mType != 0) ? 1 : 0; i < hints.mRegisters.Count; i++)
			{
				var hint = hints.mRegisters[i];
				if (hint.IsVirtual)
					hint = map.GetPhysical(hint);
				if (hint.IsPhysical && !result.Contains(hint.Physical) && !func.mRegInfo.IsReserved(hint) && (order.IndexOf(hint.Physical) >= 0))
					result.Add(hint.Physical);
			}
			return false;
		}

		public virtual float GetSpillWeightScaleFactor(TargetRegisterClass regClass) => 1;
		public virtual int GetCSRFirstUseCost => 0;

		public bool IsCalleeSavedPhysReg(MCRegister register, MachineFunction func)
		{
			if (register == 0)
				return false;
			let mask = GetCallPreservedMask(func, func.mSource.mCallingConv);
			return (mask != null) && !MachineOperand.Clobbers(mask, register);
		}

		/// The registers of a class, or of all allocatable ones, that are not reserved.
		public void GetAllocatableSet(MachineFunction func, BitVector set, TargetRegisterClass regClass = null)
		{
			set.Resize(NumRegisters);
			set.Clear();
			void AddClass(TargetRegisterClass regClass)
			{
				for (let register in regClass.GetRawAllocationOrder())
					set.Add(register);
			}
			if (regClass != null)
			{
				if (let allocatable = GetAllocatableClass(regClass))
					AddClass(allocatable);
			}
			else
			{
				for (int i < NumRegClasses)
				{
					if (GetRegClass(i).mAllocatable)
						AddClass(GetRegClass(i));
				}
			}
			for (let register in func.mRegInfo.mReserved)
				set.Remove(register);
		}

		public int GetRegSizeInBits(Register register, MachineRegisterInfo regInfo)
		{
			if (register.IsPhysical)
				return GetMinimalClass(register.Physical).mRegSize;
			let type = regInfo.GetType(register);
			return type.IsValid ? type.Bits : regInfo.GetClass(register).mRegSize;
		}

		/// Follows copies back to the register that a value comes from.
		public Register LookThroughCopies(Register register, MachineRegisterInfo regInfo)
		{
			var register;
			while (true)
			{
				let inst = regInfo.GetVirtualDef(register);
				if (!inst.IsCopyLike)
					return register;
				let source = inst[inst.IsCopy ? 1 : 2].Reg;
				if (!source.IsVirtual)
					return source;
				register = source;
			}
		}

		// Text

		/// Like $eax or %5.sub_8bit; a colon instead of the point is what upstream shows outside of MIR.
		public void PrintRegister(Register register, String strBuffer, int subIndex = 0)
		{
			if (!register.IsValid)
				strBuffer.Append("$noreg");
			else if (register.IsVirtual)
				strBuffer.AppendF($"%{register.VirtualIndex}");
			else
			{
				strBuffer.Append('$');
				AppendLower(GetName(register.Physical), strBuffer);
			}
			if (subIndex != 0)
				strBuffer.Append(":", GetSubRegIndexName(subIndex));
		}

		public static void AppendLower(StringView text, String strBuffer)
		{
			for (let c in text.RawChars)
				strBuffer.Append(c.ToLower);
		}

		public void PrintUnit(MCRegUnit unit, String strBuffer)
		{
			for (let root in mUnitRoots[unit])
				strBuffer.Append((@root.Index > 0) ? "~" : "", GetName(root));
		}
	}
}
