// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TreePredicateFn of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The condition that a pattern fragment puts on the node it matches.
class TreePredicateFn
{
	public TreePattern mFragment;
	/// Whether there is no condition.
	public readonly bool mIsAlwaysTrue;
	/// Whether the code reads operands of the fragment by their names.
	public readonly bool mUsesOperands;

	public this(TreePattern fragment)
	{
		mFragment = fragment;
		let hasNodeCode = Has("IsLoad") || Has("IsStore") || Has("IsAtomic") || Has("HasNoUse") || Has("HasOneUse") || !Def.GetString("PredicateCode").IsEmpty;
		let hasImmediateCode = !ImmediateCode.IsEmpty;
		if (hasNodeCode && hasImmediateCode)
			Fail(".td file corrupt: can't have a node predicate *and* an imm predicate");
		if (HasGISelCode && HasGISelLeafCode)
			Fail(".td file corrupt: can't have GISelPredicateCode *and* GISelLeafPredicateCode");
		mIsAlwaysTrue = !hasNodeCode && !hasImmediateCode;
		mUsesOperands = Has("PredicateCodeUsesOperands");
	}

	public Record Def => mFragment.mRecord;

	[NoReturn]
	void Fail(StringView message) => Def.mRecords.mDiag.Fatal(Def.mLocs, message);

	/// Whether a property is set to a value.
	public bool Has(StringView field, bool value = true) => !Def.IsUnset(field) && (Def.GetBit(field) == value);

	/// The code for the value of an immediate, or empty.
	public StringView ImmediateCode => Def.GetString("ImmediateCode");

	/// The type of the variable that has the immediate.
	public StringView ImmediateType => Has("IsAPInt") ? "const APInt &" : Has("IsAPFloat") ? "const APFloat &" : "int64_t";
	public StringView ImmediateTypeIdentifier => Has("IsAPInt") ? "APInt" : Has("IsAPFloat") ? "APFloat" : "I64";

	/// Whether there is code for machine instructions, or for single operands.
	public bool HasGISelCode => !Def.GetString("GISelPredicateCode").IsEmpty;
	public bool HasGISelLeafCode => (Def.GetValue("GISelLeafPredicateCode") != null) && !Def.IsUnset("GISelLeafPredicateCode");

	public Record MemoryType => Def.IsUnset("MemoryVT") ? null : Def.GetDef("MemoryVT");
	public Record ScalarMemoryType => Def.IsUnset("ScalarMemoryVT") ? null : Def.GetDef("ScalarMemoryVT");
	public ListInit AddressSpaces => Def.IsUnset("AddressSpaces") ? null : Def.GetList("AddressSpaces");
	public int64 MinAlignment => Def.IsUnset("MinAlignment") ? 0 : Def.GetInt("MinAlignment");

	/// The name of the function in the generated code.
	public void AppendName(String strBuffer) => strBuffer.AppendF($"Predicate_{Def.Name}");

	/// A property with its name, which can be the opposite of a field.
	struct Property : this(StringView mName, StringView mField, bool mValue)
	{
		public this(StringView name) : this(name, name, true)
		{
		}
	}

	static Property[4] sExtensions = .(.("IsNonExtLoad"), .("IsAnyExtLoad"), .("IsSignExtLoad"), .("IsZeroExtLoad"));
	static StringView[4] sExtensionNames = .("NON_EXTLOAD", "EXTLOAD", "SEXTLOAD", "ZEXTLOAD");
	static Property[2] sTruncations = .(.("IsNonTruncStore", "IsTruncStore", false), .("IsTruncStore"));
	static Property[9] sOrderings = .(.("IsAtomicOrderingMonotonic"), .("IsAtomicOrderingAcquire"), .("IsAtomicOrderingRelease"),
		.("IsAtomicOrderingAcquireRelease"), .("IsAtomicOrderingSequentiallyConsistent"),
		.("IsAtomicOrderingAcquireOrStronger"), .("IsAtomicOrderingReleaseOrStronger"),
		.("IsAtomicOrderingWeakerThanAcquire", "IsAtomicOrderingAcquireOrStronger", false),
		.("IsAtomicOrderingWeakerThanRelease", "IsAtomicOrderingReleaseOrStronger", false));

	int CountSet(Span<Property> properties)
	{
		int count = 0;
		for (let property in properties)
			count += Has(property.mField, property.mValue) ? 1 : 0;
		return count;
	}

	/// Reports the first property that is set, although it needs another one.
	void Forbid(Span<Property> properties, StringView message)
	{
		for (let property in properties)
		{
			if (Has(property.mField, property.mValue))
				Fail(scope $"{property.mName}{message}");
		}
	}

	void CheckProperties()
	{
		let isLoad = Has("IsLoad"), isStore = Has("IsStore"), isAtomic = Has("IsAtomic");
		if (!isLoad && !isStore && !isAtomic && (MemoryType != null))
			Fail("MemoryVT requires IsLoad or IsStore or IsAtomic");
		if (!isLoad && !isStore)
		{
			if (Has("IsUnindexed"))
				Fail("IsUnindexed requires IsLoad or IsStore");
			if (ScalarMemoryType != null)
				Fail("ScalarMemoryVT requires IsLoad or IsStore");
		}
		if ((isLoad ? 1 : 0) + (isStore ? 1 : 0) + (isAtomic ? 1 : 0) > 1)
			Fail("IsLoad, IsStore, and IsAtomic are mutually exclusive");

		let hasMemory = (MemoryType != null) || (AddressSpaces != null);
		let hasAccess = hasMemory || Has("IsUnindexed") || (ScalarMemoryType != null) || (MinAlignment >= 1);
		if (isLoad)
		{
			if (!hasAccess && (CountSet(sExtensions) == 0))
				Fail("IsLoad cannot be used by itself");
		}
		else if (!isAtomic)
			Forbid(sExtensions, " requires IsLoad or IsAtomic");
		if (isStore)
		{
			if (!hasAccess && (CountSet(sTruncations) == 0))
				Fail("IsStore cannot be used by itself");
		}
		else
			Forbid(sTruncations, " requires IsStore");
		if (isAtomic)
		{
			if (!hasMemory && (CountSet(sExtensions) == 0) && (CountSet(sOrderings) == 0))
				Fail("IsAtomic cannot be used by itself");
		}
		else
		{
			// Upstream lets the last one pass.
			Forbid(Span<Property>(&sOrderings, sOrderings.Count - 1), " requires IsAtomic");
		}
	}

	/// Appends the checks of the properties and the code of the fragment, which works on the node N.
	void AppendNodeCode(String strBuffer)
	{
		CheckProperties();
		let start = strBuffer.Length;
		let isLoad = Has("IsLoad"), isStore = Has("IsStore"), isAtomic = Has("IsAtomic");
		if (isLoad || isStore || isAtomic)
		{
			if (let spaces = AddressSpaces)
			{
				strBuffer.Append("unsigned AddrSpace = cast<MemSDNode>(N)->getAddressSpace();\n if (");
				for (let space in spaces.Elements)
				{
					let number = space as IntInit;
					if (number == null)
						Fail("AddressSpaces element must be integer");
					strBuffer.AppendF($"{(@space.Index > 0) ? " && " : ""}AddrSpace != {(uint64)number.mValue}");
				}
				strBuffer.Append(")\nreturn false;\n");
			}
			if (MinAlignment > 0)
				strBuffer.AppendF($"if (cast<MemSDNode>(N)->getAlign() < Align({MinAlignment}))\nreturn false;\n");
			if (let type = MemoryType)
				strBuffer.AppendF($"if (cast<MemSDNode>(N)->getMemoryVT() != MVT::{type.Name}) return false;\n");
		}

		if (isAtomic)
		{
			let orderings = StringView[?]("Monotonic", "Acquire", "Release", "AcquireRelease", "SequentiallyConsistent");
			for (int i < orderings.Count)
			{
				if (Has(sOrderings[i].mField))
					strBuffer.AppendF($"if (cast<AtomicSDNode>(N)->getMergedOrdering() != AtomicOrdering::{orderings[i]}) return false;\n");
			}
			for (let strength in StringView[?]("Acquire", "Release"))
			{
				let field = scope $"IsAtomicOrdering{strength}OrStronger";
				if (Has(field))
					strBuffer.AppendF($"if (!is{strength}OrStronger(cast<AtomicSDNode>(N)->getMergedOrdering())) return false;\n");
				if (Has(field, false))
					strBuffer.AppendF($"if (is{strength}OrStronger(cast<AtomicSDNode>(N)->getMergedOrdering())) return false;\n");
			}
		}

		void AppendExtension(StringView cls)
		{
			if (CountSet(sExtensions) > 1)
				Fail("IsNonExtLoad, IsAnyExtLoad, IsSignExtLoad, and IsZeroExtLoad are mutually exclusive");
			for (int i < sExtensions.Count)
			{
				if (Has(sExtensions[i].mField))
					strBuffer.AppendF($"if (cast<{cls}>(N)->getExtensionType() != ISD::{sExtensionNames[i]}) return false;\n");
			}
		}
		if (isAtomic)
			AppendExtension("AtomicSDNode");
		if (isLoad || isStore)
		{
			let cls = isLoad ? "LoadSDNode" : "StoreSDNode";
			if (Has("IsUnindexed"))
				strBuffer.AppendF($"if (cast<{cls}>(N)->getAddressingMode() != ISD::UNINDEXED) return false;\n");
			if (isLoad)
				AppendExtension(cls);
			else if (CountSet(sTruncations) > 0)
				strBuffer.AppendF($" if ({Has("IsTruncStore") ? "!" : ""}cast<StoreSDNode>(N)->isTruncatingStore()) return false;\n");
			if (let type = ScalarMemoryType)
				strBuffer.AppendF($"if (cast<{cls}>(N)->getMemoryVT().getScalarType() != MVT::{type.Name}) return false;\n");
		}

		if (Has("HasNoUse"))
			strBuffer.Append("if (N->hasAnyUseOfValue(0)) return false;\n");
		if (Has("HasOneUse"))
			strBuffer.Append("if (!N->hasNUsesOfValue(1, 0)) return false;\n");
		let code = Def.GetString("PredicateCode");
		strBuffer.Append(code);
		if (code.IsEmpty && (strBuffer.Length > start))
			strBuffer.Append("return true;\n");
	}

	/// Appends the body of the function that evaluates the condition for the value Op.
	public void AppendCode(String strBuffer)
	{
		if (!ImmediateCode.IsEmpty)
		{
			let message = " cannot be used with ImmLeaf or its subclasses";
			Forbid(Property[?](.("IsLoad"), .("IsStore"), .("IsUnindexed")), message);
			Forbid(sExtensions, message);
			Forbid(sTruncations, message);
			if (MemoryType != null)
				Fail(scope $"MemoryVT{message}");
			if (ScalarMemoryType != null)
				Fail(scope $"ScalarMemoryVT{message}");
			strBuffer.AppendF($"    {ImmediateType} Imm = ");
			if (Has("IsAPFloat"))
				strBuffer.Append("cast<ConstantFPSDNode>(Op.getNode())->getValueAPF();\n");
			else if (Has("IsAPInt"))
				strBuffer.Append("Op->getAsAPIntVal();\n");
			else
				strBuffer.Append("cast<ConstantSDNode>(Op.getNode())->getSExtValue();\n");
			strBuffer.Append(ImmediateCode);
			return;
		}

		// All alternatives have to match the same class of nodes.
		StringView cls = "";
		for (let tree in mFragment.mTrees)
		{
			let treeClass = tree.IsLeaf ? "SDNode" : mFragment.mPatterns.GetNodeInfo(tree.mOperator).mClassName;
			if (cls.IsEmpty)
				cls = treeClass;
			else if (cls != treeClass)
				Fail("PatFrags trees do not have consistent class");
		}
		if (cls == "SDNode")
			strBuffer.Append("    SDNode *N = Op.getNode();\n");
		else
			strBuffer.AppendF($"    auto *N = cast<{cls}>(Op.getNode());\n");
		strBuffer.Append("    (void)N;\n");
		AppendNodeCode(strBuffer);
	}
}
