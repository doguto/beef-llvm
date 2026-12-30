// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of RegisterInfoEmitter::runTargetDesc and debugDump in llvm/utils/TableGen/RegisterInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.TableGen;

namespace bltblgen;

extension RegisterInfoEmitter
{
	/// Appends the rows that say which index two indices make, and those for the way back.
	void EmitComposeSubRegIndices(String os)
	{
		let indices = mBank.mSubRegIndices;
		let count = indices.Count;
		// Indices share a row if they agree wherever both can be composed.
		let rows = scope List<CodeGenSubRegIndex[]>();
		defer { ClearAndDeleteItems!(rows); }
		let rowOfIndex = scope List<int>();
		for (let index in indices)
		{
			bool Fits(CodeGenSubRegIndex[] row)
			{
				for (let item in index.mComposed)
				{
					let entry = row[item.key.mEnumValue - 1];
					if ((entry != null) && (entry != item.value))
						return false;
				}
				return true;
			}
			int found = 0;
			while ((found < rows.Count) && !Fits(rows[found]))
				found++;
			if (found == rows.Count)
				rows.Add(new CodeGenSubRegIndex[count]);
			for (let item in index.mComposed)
				rows[found][item.key.mEnumValue - 1] = item.value;
			rowOfIndex.Add(found);
		}

		void Append(CodeGenSubRegIndex index)
		{
			if (index == null)
				os.Append('0');
			else
				index.AppendQualifiedName(os);
			os.Append(", ");
		}

		let indexType = CodeGenTypes.GetMinimalType((.)count + 1);
		os.AppendF($"unsigned {mClassName}::composeSubRegIndicesImpl(unsigned IdxA, unsigned IdxB) const {{\n");
		if (rows.Count > 1)
		{
			os.AppendF($"  static const {CodeGenTypes.GetMinimalType((.)rows.Count)} RowMap[{count}] = {{\n    ");
			for (let row in rowOfIndex)
				os.AppendF($"{row}, ");
			os.Append("\n  };\n");
		}
		os.AppendF($"  static const {indexType} Rows[{rows.Count}][{count}] = {{\n");
		for (let row in rows)
		{
			os.Append("    { ");
			for (let entry in row)
				Append(entry);
			os.Append("},\n");
		}
		os.AppendF($"  }};\n\n  --IdxA; assert(IdxA < {count}); (void) IdxA;\n  --IdxB; assert(IdxB < {count});\n");
		os.AppendF($"  return Rows[{(rows.Count > 1) ? "RowMap[IdxA]" : "0"}][IdxB];\n}}\n\n");

		os.AppendF($"unsigned {mClassName}::reverseComposeSubRegIndicesImpl(unsigned IdxA, unsigned IdxB) const {{\n");
		os.AppendF($"  static const {indexType} Table[{count}][{count}] = {{\n");
		for (int a < count)
		{
			os.Append("    { ");
			for (let b in indices)
			{
				// Of several indices the first one is used.
				CodeGenSubRegIndex found = null;
				let row = rows[rowOfIndex[a]];
				for (int i = 0; (i < count) && (found == null); i++)
				{
					if (row[i] == b)
						found = indices[i];
				}
				Append(found);
			}
			os.Append("},\n");
		}
		os.AppendF($"  }};\n\n  --IdxA; assert(IdxA < {count});\n  --IdxB; assert(IdxB < {count});\n  return Table[IdxA][IdxB];\n  }}\n\n");
	}

	/// Appends the functions that move lanes between a register and its sub-registers.
	void EmitComposeSubRegIndexLaneMask(String os)
	{
		let indices = mBank.mSubRegIndices;
		let sequences = scope List<List<MaskRolPair>>();
		let positions = scope List<int>();
		int maxPosition = 0;
		for (let index in indices)
		{
			let transform = index.mLaneMaskTransform;
			bool IsSame(List<MaskRolPair> sequence)
			{
				if (sequence.Count != transform.Count)
					return false;
				for (int i < sequence.Count)
				{
					if ((sequence[i].mMask != transform[i].mMask) || (sequence[i].mRotateLeft != transform[i].mRotateLeft))
						return false;
				}
				return true;
			}
			int position = 0, found = 0;
			for (; (found < sequences.Count) && !IsSame(sequences[found]); found++)
				position += sequences[found].Count + 1;
			if (found == sequences.Count)
				sequences.Add(transform);
			positions.Add(position);
			maxPosition = Math.Max(maxPosition, position);
		}

		os.Append("  struct MaskRolOp {\n    LaneBitmask Mask;\n    uint8_t  RotateLeft;\n  };\n  static const MaskRolOp LaneMaskComposeSequences[] = {\n");
		int position = 0;
		for (let sequence in sequences)
		{
			os.Append("    ");
			for (let step in sequence)
			{
				os.Append("{ ");
				AppendMask(os, step.mMask);
				os.AppendF($", {step.mRotateLeft,2} }}, ");
			}
			os.AppendF($"{{ LaneBitmask::getNone(), 0 }}{(@sequence.Index + 1 < sequences.Count) ? ", " : ""}  // Sequence {position}\n");
			position += sequence.Count + 1;
		}
		os.AppendF($"  }};\n  static const {CodeGenTypes.GetMinimalType((.)maxPosition)} CompositeSequences[] = {{\n");
		for (let index in indices)
			os.AppendF($"    {positions[@index.Index]}{(@index.Index + 1 < indices.Count) ? "," : ""} // to {index.mName}\n");
		os.Append("  };\n\n");

		for (let isReverse in bool[?](false, true))
		{
			let name = isReverse ? "reverseComposeSubRegIndexLaneMaskImpl(unsigned IdxA,  LaneBitmask LaneMask)" :
				"composeSubRegIndexLaneMaskImpl(unsigned IdxA, LaneBitmask LaneMask)";
			os.AppendF($"LaneBitmask {mClassName}::{name} const {{\n");
			if (isReverse)
				os.Append("  LaneMask &= getSubRegIndexLaneMask(IdxA);\n");
			os.AppendF($"  --IdxA; assert(IdxA < {indices.Count} && \"Subregister index out of bounds\");\n");
			os.Append("  LaneBitmask Result;\n  for (const MaskRolOp *Ops =\n       &LaneMaskComposeSequences[CompositeSequences[IdxA]];\n       Ops->Mask.any(); ++Ops) {\n");
			os.Append("    LaneBitmask::Type M = LaneMask.getAsInteger()");
			if (!isReverse)
				os.Append(" & Ops->Mask.getAsInteger()");
			let first = isReverse ? ">>" : "<<", second = isReverse ? "<<" : ">>";
			os.AppendF($";\n    if (unsigned S = Ops->RotateLeft)\n      Result |= LaneBitmask((M {first} S) | (M {second} (LaneBitmask::BitWidth - S)));\n");
			os.Append("    else\n      Result |= LaneBitmask(M);\n  }\n  return Result;\n}\n\n");
		}
	}

	/// Appends a function that looks up a class by a class and an index.
	void EmitClassTable(String os, StringView name, delegate void(CodeGenRegisterClass cls, CodeGenSubRegIndex index) emitEntry)
	{
		let classes = mBank.mRegClasses;
		let count = mBank.mSubRegIndices.Count;
		if (classes.Count > 0xFFFF)
			mRecords.mDiag.Fatal("Too many register classes.");
		os.AppendF($"const TargetRegisterClass *{mClassName}::{name}(const TargetRegisterClass *RC, unsigned Idx) const {{\n");
		os.AppendF($"  static const {(classes.Count <= 0xFF) ? "uint8_t" : "uint16_t"} Table[{classes.Count}][{count}] = {{\n");
		for (let cls in classes)
		{
			os.AppendF($"    {{\t// {cls.mName}\n");
			for (let index in mBank.mSubRegIndices)
				emitEntry(cls, index);
			os.Append("    },\n");
		}
		os.Append("  };\n  assert(RC && \"Missing regclass\");\n  if (!Idx) return RC;\n  --Idx;\n");
		os.AppendF($"  assert(Idx < {count} && \"Bad subreg\");\n  unsigned TV = Table[RC->getID()][Idx];\n  return TV ? getRegClass(TV - 1) : nullptr;\n}}\n\n");
	}

	/// The types of a class in a mode.
	static void GetTypes(CodeGenRegisterClass cls, int mode, List<int32> types)
	{
		for (let type in cls.mTypes)
		{
			if (type.HasDefault || type.HasMode(mode))
				types.Add(type[mode]);
		}
	}

	void EmitTargetDesc(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Target Register and Register Classes Information");
		let target = mTarget.Name;
		let classes = mBank.mRegClasses;
		let indices = mBank.mSubRegIndices;
		let registers = mBank.mRegisters;
		let modes = mTarget.mModes;
		os.AppendF($"namespace llvm {{\n\nextern const MCRegisterClass {target}MCRegisterClasses[];\n");

		let allocatable = scope HashSet<Record>();
		for (let cls in classes)
		{
			if (!cls.mIsAllocatable)
				continue;
			for (let def in cls.mOrders[0])
				allocatable.Add(def);
		}

		let typeLists = scope SequenceToOffsetTable<int32>(mTarget.mValueTypes.GetNumber("Other"));
		for (int mode < modes.Count)
		{
			for (let cls in classes)
				typeLists.Add(GetTypes(cls, mode, .. scope .()));
		}
		typeLists.Layout();
		os.Append("\nstatic const MVT::SimpleValueType VTLists[] = {\n");
		typeLists.Emit(os, scope (strBuffer, type) => strBuffer.AppendF($"MVT::{mTarget.mValueTypes.GetName(type)}"));
		os.Append("};\n");

		os.Append("\nstatic const char *SubRegIndexNameTable[] = { \"");
		for (let index in indices)
			os.AppendF($"{index.mName}\", \"");
		os.Append("\" };\n\n");

		os.Append("static const TargetRegisterInfo::SubRegCoveredBits SubRegIdxRangeTable[] = {\n");
		for (int mode < modes.Count)
		{
			os.Append("  { 65535, 65535 },\n");
			for (let index in indices)
				os.AppendF($"  {{ {index.mRange[mode].mOffset}, {index.mRange[mode].mSize} }},\t// {index.mName}\n");
		}
		os.Append("};\n\n");

		os.Append("\nstatic const LaneBitmask SubRegIndexLaneMaskTable[] = {\n  LaneBitmask::getAll(),\n");
		for (let index in indices)
		{
			os.Append("  ");
			AppendMask(os, index.mLaneMask);
			os.AppendF($", // {index.mName}\n");
		}
		os.Append(" };\n\n\n");

		EmitClasses(os, typeLists);

		os.Append("\nnamespace {\n  const TargetRegisterClass *const RegisterClasses[] = {\n");
		for (let cls in classes)
		{
			os.Append("    &");
			cls.AppendQualifiedName(os);
			os.Append("RegClass,\n");
		}
		os.Append("  };\n} // end anonymous namespace\n");

		// The costs of all registers for one index are next to each other.
		int costCount = 1;
		for (let reg in registers)
			costCount = Math.Max(costCount, reg.mCostPerUse.Count);
		os.Append("\nstatic const uint8_t CostPerUseTable[] = { \n");
		for (int i < costCount)
		{
			os.Append("0, ");
			for (let reg in registers)
				os.AppendF($"{(uint32)((i < reg.mCostPerUse.Count) ? reg.mCostPerUse[i] : 0)}, ");
		}
		os.Append("};\n\n\nstatic const bool InAllocatableClassTable[] = { \nfalse, ");
		for (let reg in registers)
			os.Append(allocatable.Contains(reg.mDef) ? "true, " : "false, ");
		os.Append("};\n\n");
		os.AppendF($"\nstatic const TargetRegisterInfoDesc {target}RegInfoDesc = {{ // Extra Descriptors\nCostPerUseTable, {costCount}, InAllocatableClassTable}};\n\n");

		if (!indices.IsEmpty)
		{
			EmitComposeSubRegIndices(os);
			EmitComposeSubRegIndexLaneMask(os);
			EmitClassTable(os, "getSubClassWithSubReg", scope [&](cls, index) =>
				{
					let subClass = cls.GetSubClassWithSubReg(index);
					if (subClass != null)
						os.AppendF($"      {subClass.mEnumValue + 1},\t// {index.mName} -> {subClass.mName}\n");
					else
						os.AppendF($"      0,\t// {index.mName}\n");
				});
			EmitClassTable(os, "getSubRegisterClass", scope [&](cls, index) =>
				{
					if (cls.GetMatchingSubClassWithSubRegs(mBank, index, ?, let subRegClass))
						os.AppendF($"      {subRegClass.mEnumValue + 1},\t// {cls.mName}:{index.mName} -> {subRegClass.mName}\n");
					else
						os.AppendF($"      0,\t// {cls.mName}:{index.mName}\n");
				});
		}

		EmitRegUnitPressure(os);
		EmitBaseClasses(os);

		for (let declaration in StringView[?]("MCRegisterDesc {}RegDesc[]", "int16_t {}RegDiffLists[]", "LaneBitmask {}LaneMaskLists[]", "char {}RegStrings[]",
			"char {}RegClassStrings[]", "MCPhysReg {}RegUnitRoots[][2]", "uint16_t {}SubRegIdxLists[]", "uint16_t {}RegEncodingTable[]"))
		{
			let text = scope String(declaration);
			text.Replace("{}", target);
			os.AppendF($"extern const {text};\n");
		}
		EmitRegMappingTables(os, true);
		os.AppendF($"{mClassName}::\n{mClassName}(unsigned RA, unsigned DwarfFlavour, unsigned EHFlavour,\n      unsigned PC, unsigned HwMode)\n");
		os.AppendF($"  : TargetRegisterInfo(&{target}RegInfoDesc, RegisterClasses, RegisterClasses+{classes.Count},\n");
		os.Append("             SubRegIndexNameTable, SubRegIdxRangeTable, SubRegIndexLaneMaskTable,\n             ");
		AppendMask(os, mBank.mCoveringLanes);
		os.AppendF($", RegClassInfos, VTLists, HwMode) {{\n  InitMCRegisterInfo({target}RegDesc, {registers.Count + 1}, RA, PC,\n");
		let indent = "                     ";
		os.AppendF($"{indent}{target}MCRegisterClasses, {classes.Count},\n{indent}{target}RegUnitRoots,\n{indent}{mBank.mNativeRegUnitCount},\n");
		os.AppendF($"{indent}{target}RegDiffLists,\n{indent}{target}LaneMaskLists,\n{indent}{target}RegStrings,\n{indent}{target}RegClassStrings,\n");
		os.AppendF($"{indent}{target}SubRegIdxLists,\n{indent}{indices.Count + 1},\n{indent}{target}RegEncodingTable);\n\n");
		EmitRegMapping(os, true);
		os.Append("}\n\n");

		EmitCalleeSavedRegs(os);

		void EmitCategory(StringView method, StringView category, StringView test)
		{
			os.AppendF($"bool {mClassName}::\n{method} const {{\n  return\n");
			for (let item in mBank.mRegCategories)
			{
				if (item.mDef.Name != category)
					continue;
				for (let cls in item.mClasses)
				{
					os.Append("      ");
					cls.AppendQualifiedName(os);
					os.AppendF($"RegClass.{test} ||\n");
				}
				break;
			}
			os.Append("      false;\n}\n\n");
		}
		EmitCategory("isGeneralPurposeRegister(const MachineFunction &MF, MCRegister PhysReg)", "GeneralPurposeRegisters", "contains(PhysReg)");
		EmitCategory("isGeneralPurposeRegisterClass(const TargetRegisterClass *RC)", "GeneralPurposeRegisters", "hasSubClassEq(RC)");
		EmitCategory("isFixedRegister(const MachineFunction &MF, MCRegister PhysReg)", "FixedRegisters", "contains(PhysReg)");
		EmitCategory("isArgumentRegister(const MachineFunction &MF, MCRegister PhysReg)", "ArgumentRegisters", "contains(PhysReg)");
		os.AppendF($"bool {mClassName}::\nisConstantPhysReg(MCRegister PhysReg) const {{\n  return\n");
		for (let reg in registers)
		{
			if (!reg.mIsConstant)
				continue;
			os.Append("      PhysReg == ");
			CodeGenTarget.AppendQualifiedName(os, reg.mDef);
			os.Append(" ||\n");
		}
		os.Append("      false;\n}\n\n");

		EmitCalleeSavedList(os, "ArrayRef<const char *>", "getRegMaskNames", "static const char *Names[]", "\"", "\"", "Names");
		os.AppendF($"const {target}FrameLowering *\n{mClassName}::getFrameLowering(const MachineFunction &MF) {{\n");
		os.AppendF($"  return static_cast<const {target}FrameLowering *>(\n      MF.getSubtarget().getFrameLowering());\n}}\n\n}} // end namespace llvm\n\n");
	}

	/// Appends the descriptions of the register classes.
	void EmitClasses(String os, SequenceToOffsetTable<int32> typeLists)
	{
		let classes = mBank.mRegClasses;
		let modes = mTarget.mModes;
		os.Append("\nstatic const TargetRegisterInfo::RegClassInfo RegClassInfos[] = {\n");
		for (int mode < modes.Count)
		{
			os.AppendF($"  // Mode = {mode} ({(mode == 0) ? "Default" : modes.GetName(mode)})\n");
			for (let cls in classes)
			{
				let size = cls.mSizes[mode];
				os.AppendF($"  {{ {size.mRegSize}, {size.mSpillSize}, {size.mSpillAlignment}, /*VTLists+*/{typeLists.Get(GetTypes(cls, mode, .. scope .()))} }},    // {cls.mName}\n");
			}
		}
		os.Append("};\n");

		// The mask of the sub-classes, then for each index that leads into the class the mask of the classes it leads from.
		let indexLists = scope List<List<int32>>();
		defer { ClearAndDeleteItems!(indexLists); }
		let indexTable = scope SequenceToOffsetTable<int32>(0);
		let mask = scope BitVector(classes.Count);
		for (let cls in classes)
		{
			os.AppendF($"static const uint32_t {cls.mName}SubClassMask[] = {{\n  ");
			AppendBits(os, cls.mSubClasses, 32);
			let list = new List<int32>();
			indexLists.Add(list);
			for (let index in mBank.mSubRegIndices)
			{
				mask.Clear();
				cls.GetSuperRegClasses(index, mask);
				if (mask.IsEmpty)
					continue;
				list.Add((.)index.mEnumValue);
				os.Append("\n  ");
				AppendBits(os, mask, 32);
				os.AppendF($"// {index.mName}");
			}
			indexTable.Add(list);
			os.Append("\n};\n\n");
		}
		os.Append("static const uint16_t SuperRegIdxSeqs[] = {\n");
		indexTable.Layout();
		indexTable.Emit(os, scope => AppendInt);
		os.Append("};\n\n");

		for (let cls in classes)
		{
			if (cls.mSuperClasses.IsEmpty)
				continue;
			os.AppendF($"static unsigned const {cls.mName}Superclasses[] = {{\n");
			for (let superClass in cls.mSuperClasses)
			{
				os.Append("  ");
				superClass.AppendQualifiedName(os);
				os.Append("RegClassID,\n");
			}
			os.Append("};\n\n");
		}

		for (let cls in classes)
		{
			if (cls.mAltOrderSelect.IsEmpty)
				continue;
			os.AppendF($"\nstatic inline unsigned {cls.mName}AltOrderSelect(const MachineFunction &MF, bool Rev) {{");
			os.Append(cls.mAltOrderSelect);
			os.AppendF($"}}\n\nstatic ArrayRef<MCPhysReg> {cls.mName}GetRawAllocationOrder(const MachineFunction &MF, bool Rev) {{\n");
			for (int i = 1; i < cls.mOrders.Count; i++)
			{
				if (cls.mOrders[i].IsEmpty)
					continue;
				os.AppendF($"  static const MCPhysReg AltOrder{i}[] = {{");
				for (let def in cls.mOrders[i])
				{
					os.Append((@def.Index > 0) ? ", " : " ");
					CodeGenTarget.AppendQualifiedName(os, def);
				}
				os.Append(" };\n");
			}
			os.AppendF($"  const MCRegisterClass &MCR = {mTarget.Name}MCRegisterClasses[");
			cls.AppendQualifiedName(os);
			os.Append("RegClassID];\n  const ArrayRef<MCPhysReg> Order[] = {\n    ArrayRef(MCR.begin(), MCR.getNumRegs()");
			for (int i = 1; i < cls.mOrders.Count; i++)
			{
				if (cls.mOrders[i].IsEmpty)
					os.Append("),\n    ArrayRef<MCPhysReg>(");
				else
					os.AppendF($"),\n    ArrayRef(AltOrder{i}");
			}
			os.AppendF($")\n  }};\n  const unsigned Select = {cls.mName}AltOrderSelect(MF, Rev);\n  assert(Select < {cls.mOrders.Count});\n  return Order[Select];\n}}\n");
		}

		os.AppendF($"\nnamespace {classes[0].mNamespace} {{   // Register class instances\n");
		for (let cls in classes)
		{
			os.AppendF($"  extern const TargetRegisterClass {cls.mName}RegClass = {{\n    &{mTarget.Name}MCRegisterClasses[{cls.mName}RegClassID],\n");
			os.AppendF($"    {cls.mName}SubClassMask,\n    SuperRegIdxSeqs + {indexTable.Get(indexLists[@cls.Index])},\n    ");
			AppendMask(os, cls.mLaneMask);
			os.AppendF($",\n    {cls.mAllocationPriority},\n    {cls.mGlobalPriority ? "true" : "false"},\n    0x{cls.mTSFlags:x2}, /* TSFlags */\n");
			os.AppendF($"    {cls.mHasDisjunctSubRegs ? "true" : "false"}, /* HasDisjunctSubRegs */\n    {cls.mCoveredBySubRegs ? "true" : "false"}, /* CoveredBySubRegs */\n    ");
			if (cls.mSuperClasses.IsEmpty)
				os.Append("nullptr, ");
			else
				os.AppendF($"{cls.mName}Superclasses,  ");
			os.AppendF($"{cls.mSuperClasses.Count},\n    ");
			if (cls.mAltOrderSelect.IsEmpty)
				os.Append("nullptr\n");
			else
				os.AppendF($"{cls.mName}GetRawAllocationOrder\n");
			os.Append("  };\n\n");
		}
		os.AppendF($"}} // end namespace {classes[0].mNamespace}\n");
	}

	/// Appends the function that maps registers to the first of the classes with a BaseClassOrder that contains them.
	void EmitBaseClasses(String os)
	{
		let baseClasses = scope List<CodeGenRegisterClass>();
		for (let cls in mBank.mRegClasses)
		{
			if (cls.HasBaseClassOrder)
				baseClasses.Add(cls);
		}
		if (baseClasses.IsEmpty)
			return;
		StableSort.Sort(baseClasses, scope (a, b) => a.mDef.GetInt("BaseClassOrder") <=> b.mDef.GetInt("BaseClassOrder"));
		os.AppendF($"\n// Register to base register class mapping\n\n\nconst TargetRegisterClass *{mClassName}::getPhysRegBaseClass(MCRegister Reg) const {{\n");
		os.AppendF($"  static const uint16_t InvalidRegClassID = UINT16_MAX;\n\n  static const uint16_t Mapping[{mBank.mRegisters.Count + 1}] = {{\n");
		os.Append("    InvalidRegClassID,  // NoRegister\n");
		for (let reg in mBank.mRegisters)
		{
			CodeGenRegisterClass baseClass = null;
			for (let cls in baseClasses)
			{
				if (cls.Contains(reg))
				{
					baseClass = cls;
					break;
				}
			}
			os.Append("    ");
			if (baseClass == null)
				os.Append("Invalid");
			else
				baseClass.AppendQualifiedName(os);
			os.AppendF($"RegClassID,  // {reg.Name}\n");
		}
		os.Append("""
			  };

			  assert(Reg < ArrayRef(Mapping).size());
			  unsigned RCID = Mapping[Reg.id()];
			  if (RCID == InvalidRegClassID)
			    return nullptr;
			  return RegisterClasses[RCID];
			}

			""");
	}

	void EmitCalleeSavedRegs(String os)
	{
		let constants = scope List<Record>();
		for (let reg in mBank.mRegisters)
		{
			if (reg.mIsConstant)
				constants.Add(reg.mDef);
		}
		for (let def in mRecords.GetAllDerivedDefinitions("CalleeSavedRegs"))
		{
			let saved = mBank.mSets.Expand(def);
			os.AppendF($"static const MCPhysReg {def.Name}_SaveList[] = {{ ");
			for (let reg in saved)
			{
				CodeGenTarget.AppendQualifiedName(os, reg);
				os.Append(", ");
			}
			os.Append("0 };\n");

			let covered = scope BitVector();
			mBank.ComputeCoveredRegisters(saved, covered);
			if (let others = def.GetValueInit("OtherPreserved") as DagInit)
			{
				let set = scope RecSet();
				mBank.mSets.Evaluate(others, set, def.mLocs);
				mBank.ComputeCoveredRegisters(set.mItems, covered);
			}
			mBank.ComputeCoveredRegisters(constants, covered);
			os.AppendF($"static const uint32_t {def.Name}_RegMask[] = {{ ");
			AppendBits(os, covered, 32);
			os.Append("};\n");
		}
		os.Append("\n\n");
		EmitCalleeSavedList(os, "ArrayRef<const uint32_t *>", "getRegMasks", "static const uint32_t *const Masks[]", "", "_RegMask", "Masks");
	}

	/// Appends a function that returns something for each CalleeSavedRegs definition.
	void EmitCalleeSavedList(String os, StringView type, StringView method, StringView declaration, StringView before, StringView after, StringView array)
	{
		os.AppendF($"{type} {mClassName}::{method}() const {{\n");
		let defs = mRecords.GetAllDerivedDefinitions("CalleeSavedRegs");
		if (defs.IsEmpty)
			os.Append("  return {};\n");
		else
		{
			os.AppendF($"  {declaration} = {{\n");
			for (let def in defs)
				os.AppendF($"    {before}{def.Name}{after},\n");
			os.AppendF($"  }};\n  return ArrayRef({array});\n");
		}
		os.Append("}\n\n");
	}

	/// Appends what is known about the registers, for -register-info-debug.
	public void DebugDump(String os)
	{
		let modes = mTarget.mModes;
		void EmitModes(StringView title, delegate int(int mode) getValue)
		{
			os.AppendF($"\t{title}: {{");
			for (int mode < modes.Count)
				os.AppendF($" {(mode == 0) ? "Default" : modes.GetName(mode)}:{getValue(mode)}");
			os.Append(" }\n");
		}
		int Number(bool value) => value ? 1 : 0;

		for (let cls in mBank.mRegClasses)
		{
			os.AppendF($"RegisterClass {cls.mName}:\n");
			EmitModes("SpillSize", scope (mode) => cls.mSizes[mode].mSpillSize);
			EmitModes("SpillAlignment", scope (mode) => cls.mSizes[mode].mSpillAlignment);
			os.AppendF($"\tNumRegs: {cls.mMembers.Count}\n\tLaneMask: {cls.mLaneMask:X16}\n\tHasDisjunctSubRegs: {Number(cls.mHasDisjunctSubRegs)}\n");
			os.AppendF($"\tCoveredBySubRegs: {Number(cls.mCoveredBySubRegs)}\n\tAllocatable: {Number(cls.mIsAllocatable)}\n");
			os.AppendF($"\tAllocationPriority: {cls.mAllocationPriority}\n\tBaseClassOrder: ");
			if (cls.HasBaseClassOrder)
				os.AppendF($"{cls.mDef.GetInt("BaseClassOrder")}");
			else
				os.Append("None");
			os.Append("\n\tRegs:");
			for (let reg in cls.mMembers)
				os.AppendF($" {reg.Name}");
			os.Append("\n\tSubClasses:");
			for (let index in cls.mSubClasses)
				os.AppendF($" {mBank.mRegClasses[index].mName}");
			os.Append("\n\tSuperClasses:");
			for (let superClass in cls.mSuperClasses)
				os.AppendF($" {superClass.mName}");
			os.Append('\n');
		}
		for (let index in mBank.mSubRegIndices)
		{
			os.AppendF($"SubRegIndex {index.mName}:\n\tLaneMask: {index.mLaneMask:X16}\n\tAllSuperRegsCovered: {Number(index.mAllSuperRegsCovered)}\n");
			EmitModes("Offset", scope (mode) => index.mRange[mode].mOffset);
			EmitModes("Size", scope (mode) => index.mRange[mode].mSize);
		}
		for (let reg in mBank.mRegisters)
		{
			os.AppendF($"Register {reg.Name}:\n\tCostPerUse: ");
			for (let cost in reg.mCostPerUse)
				os.AppendF($"{cost} ");
			os.AppendF($"\n\tCoveredBySubregs: {Number(reg.mCoveredBySubRegs)}\n\tHasDisjunctSubRegs: {Number(reg.mHasDisjunctSubRegs)}\n");
			for (let (index, subReg) in reg.mSubRegs)
				os.AppendF($"\tSubReg {index.mName} = {subReg.Name}\n");
			for (let unit in reg.mNativeRegUnits)
				os.AppendF($"\tRegUnit {unit}\n");
		}
	}
}
