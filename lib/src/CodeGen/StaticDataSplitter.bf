// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/StaticDataSplitter.cpp, llvm/lib/CodeGen/StaticDataAnnotator.cpp and llvm/lib/Analysis/StaticDataProfileInfo.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

enum DataHotness : uint8
{
	case Unknown, Cold, Hot;
}

/// How often the code of a module uses constants and variables, which decides about their sections.
class StaticDataProfile
{
	// The profiler keeps larger values for itself.
	const uint64 cMaxCount = uint64.MaxValue - 2;

	Dictionary<Constant, uint64> mCounts = new .() ~ delete _;
	/// Those in functions without a profile.
	HashSet<Constant> mUncounted = new .() ~ delete _;
	/// Whether variables may already have a prefix from a profile of data accesses.
	readonly bool mUsesDataAccesses;
	readonly ProfileSummaryInfo mSummary ~ delete _;

	public this(Module module)
	{
		mSummary = new .(module);
		mUsesDataAccesses = ((module.GetModuleFlag("EnableDataAccessProf") as ConstantInt)?.ZExtValue ?? 0) != 0;
	}

	public void Add(Constant constant, uint64? count)
	{
		if (count == null)
		{
			mUncounted.Add(constant);
			return;
		}
		let old = mCounts.GetValueOrDefault(constant);
		mCounts[constant] = (count.Value > cMaxCount - Math.Min(old, cMaxCount)) ? cMaxCount : (old + count.Value);
	}

	/// Whether a variable can get another section. Those with a section or a special name keep theirs.
	public static bool CanAnnotate(GlobalVariable global)
	{
		if (global.IsDeclaration || (global.mLinkage == .AvailableExternally) || global.Name.StartsWith("llvm.") || ((global.mSection != null) && !global.mSection.IsEmpty))
			return false;
		let attributes = global.mAttributes;
		return (attributes == null) || ((attributes.Get("bss-section") == null) && (attributes.Get("data-section") == null) &&
			(attributes.Get("relro-section") == null) && (attributes.Get("rodata-section") == null));
	}

	DataHotness GetHotness(Constant constant, uint64 count)
	{
		// Hot is hot, no matter how often functions without a profile use it.
		if (mSummary.IsHotCount(count))
			return .Hot;
		// Otherwise it is not known, even if the count is low.
		return (!mUncounted.Contains(constant) && mSummary.IsColdCount(count)) ? .Cold : .Unknown;
	}

	static StringView GetName(DataHotness hotness) => (hotness == .Cold) ? "unlikely" : (hotness == .Hot) ? "hot" : "";

	static StringView GetPrefix(GlobalObject object)
	{
		let node = object.GetMetadata((.)MDKind.SectionPrefix);
		return (node != null) ? ((MDString)node.mOperands[1]).mString : "";
	}

	/// What goes into the name of the section of a constant or variable.
	public StringView GetSectionPrefix(Constant constant)
	{
		let isCounted = mCounts.TryGetValue(constant, let count);
		let global = constant as GlobalVariable;
		// Without a prefix the hotness is unknown, except for strings.
		if (mUsesDataAccesses && (global != null) && CanAnnotate(global) && !global.Name.StartsWith(".str"))
		{
			let prefix = GetPrefix(global);
			let accessed = prefix.IsEmpty ? DataHotness.Unknown : (prefix == "hot") ? DataHotness.Hot : DataHotness.Cold;
			if (!isCounted)
				return GetName(accessed);
			// Take the hotter one.
			let executed = GetHotness(constant, count);
			if ((accessed == .Hot) || (executed == .Hot))
				return "hot";
			return ((accessed == .Unknown) || (executed == .Unknown)) ? "" : "unlikely";
		}
		return isCounted ? GetName(GetHotness(constant, count)) : "";
	}

	/// Sets the prefixes of the sections of all variables, after all functions have added what they use.
	public void Annotate(Module module)
	{
		if (!mSummary.HasProfileSummary)
			return;
		for (let global in module.mGlobals)
		{
			if (!CanAnnotate(global))
				continue;
			let prefix = GetSectionPrefix(global);
			if (prefix == GetPrefix(global))
				continue;
			let context = module.mContext;
			global.SetMetadata((.)MDKind.SectionPrefix,
				prefix.IsEmpty ? null : context.GetTuple(context.GetMDString("section_prefix"), context.GetMDString(prefix)));
		}
	}
}

/// Finds out how often each block uses jump tables, constants and variables.
static class StaticDataSplitter
{
	/// The variable or constant of an operand that has its place in a section of data, or null.
	static Constant GetConstant(MachineOperand operand, MachineFunction func, TargetLoweringObjectFile objectFile)
	{
		if (operand.IsConstantPool)
			return func.mConstantPool.mEntries[operand.Index].mValue;
		if (!operand.IsGlobal)
			return null;
		let global = operand.Global as GlobalVariable;
		if ((global == null) || !global.mLinkage.IsLocal || !StaticDataProfile.CanAnnotate(global))
			return null;
		let kind = objectFile.GetKind(global);
		return ((kind == .Data) || kind.IsReadOnly || (kind == .ReadOnlyWithRel) || kind.IsBSS) ? global : null;
	}

	public static void Run(MachineFunction func, MachinePassManager manager)
	{
		let machine = func.TargetMachine;
		let module = func.mSource.mModule;
		if (machine.mStaticData == null)
			machine.mStaticData = new .(module);
		let summary = scope ProfileSummaryInfo(module);
		let objectFile = scope TargetLoweringObjectFile(func.mContext, module, machine);
		let hasProfile = summary.HasProfileSummary && func.mSource.HasProfileData;
		for (let block in func.Blocks)
		{
			uint64? count = null;
			if (hasProfile && (manager.Frequencies.GetProfileCount(manager.Frequencies[block]) case .Ok(let value)))
				count = value;
			for (let inst in block.AllInstructions)
			{
				for (let operand in ref inst.mOperands)
				{
					if (operand.IsJumpTable)
					{
						// The table is as hot as the block that jumps with it.
						if (hasProfile)
							func.mJumpTables.UpdateHotness(operand.Index, ((count != null) && summary.IsColdCount(count)) ? .Cold : .Hot);
					}
					else if (let constant = GetConstant(operand, func, objectFile))
						machine.mStaticData.Add(constant, count);
				}
			}
		}
	}
}
