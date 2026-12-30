// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/SDNodeInfoEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes an enumeration of the nodes that only one target has, and their descriptors.
class SDNodeInfoEmitter
{
	/// The nodes that share a name.
	class NodeGroup
	{
		public StringView mName;
		public List<SDNodeInfo> mNodes = new .() ~ DeleteContainerAndItems!(_);
		/// The constraints from the last to the first, as they are in the table.
		public List<SDTypeConstraint> mConstraints = new .() ~ delete _;
	}

	/// Set by -sdnode-namespace.
	public static StringView sNamespace;
	/// Set by -warn-on-skipped-nodes.
	public static bool sWarnsOnSkipped = true;

	RecordKeeper mRecords;
	CodeGenTarget mTarget ~ delete _;
	String mNamespace = new .() ~ delete _;
	/// In the order of the names.
	List<NodeGroup> mGroups = new .() ~ DeleteContainerAndItems!(_);

	public this(RecordKeeper records)
	{
		mRecords = records;
		mTarget = new .(records);
		if (sNamespace.IsNull)
			mNamespace.AppendF($"{mTarget.Name}ISD");
		else
			mNamespace.Set(sNamespace);

		let groupOfName = scope Dictionary<StringView, NodeGroup>();
		for (let def in records.GetAllDerivedDefinitions("SDNode"))
		{
			let node = new SDNodeInfo(def, mTarget);
			let separator = node.mEnumName.IndexOf("::");
			if ((separator <= 0) || (separator + 2 == node.mEnumName.Length))
			{
				WarnSkipped(node, "invalid enum name");
				delete node;
				continue;
			}
			if (node.mEnumName.Substring(0, separator) != mNamespace)
			{
				delete node;
				continue;
			}
			let name = node.mEnumName.Substring(separator + 2);
			if (groupOfName.TryAdd(name, ?, let group))
			{
				*group = new .() { mName = name };
				mGroups.Add(*group);
			}
			(*group).mNodes.Add(node);
		}
		mGroups.Sort(scope (a, b) => StringView.Compare(a.mName, b.mName, false));

		groups: for (let group in mGroups)
		{
			for (let node in group.mNodes)
			{
				if (AreCompatible(node, group.mNodes[0]))
					continue;
				for (let other in group.mNodes)
					WarnSkipped(other, "incompatible description");
				delete group;
				@group.Remove();
				continue groups;
			}
			ReadConstraints(group);
		}
	}

	static void WarnSkipped(SDNodeInfo node, StringView reason)
	{
		if (sWarnsOnSkipped)
			node.mDef.mRecords.mDiag.Warning(node.mDef.mLocs, scope $"skipped node: {reason}");
	}

	/// Only these properties are written. Others, like being commutative, can differ between nodes of one name.
	const SDNodeProperties cWritten = .HasChain | .OutGlue | .InGlue | .OptInGlue | .MemOperand | .Variadic;

	static bool AreCompatible(SDNodeInfo a, SDNodeInfo b)
	{
		return (a.mResultCount == b.mResultCount) && (a.mOperandCount == b.mOperandCount) && (a.mIsStrictFP == b.mIsStrictFP) &&
			(a.mTSFlags == b.mTSFlags) && ((a.mProperties & cWritten) == (b.mProperties & cWritten));
	}

	/// Sets the constraints of a group. It has none if its nodes disagree about them.
	static void ReadConstraints(NodeGroup group)
	{
		let constraints = group.mNodes[0].mConstraints;
		for (let node in group.mNodes)
		{
			if (node.mConstraints.Count != constraints.Count)
				return;
			for (int i < constraints.Count)
			{
				if (SDTypeConstraint.Compare(node.mConstraints[i], constraints[i]) != 0)
					return;
			}
		}
		// Sequences can share a place in the table if one ends the other. As equal starts are more likely, turn them around.
		for (int i = constraints.Count - 1; i >= 0; i--)
			group.mConstraints.Add(constraints[i]);
	}

	void AppendEnum(String os)
	{
		let guard = CodeScope.IfDef(os, "GET_SDNODE_ENUM");
		defer delete guard;
		let nameSpace = CodeScope.Namespace(os, scope $"llvm::{mNamespace}");
		defer delete nameSpace;
		if (mGroups.IsEmpty)
		{
			os.Append("static constexpr unsigned GENERATED_OPCODE_END = ISD::BUILTIN_OP_END;\n");
			return;
		}
		os.Append("enum GenNodeType : unsigned {\n");
		for (let group in mGroups)
			os.AppendF($"  {group.mName}{(@group.Index == 0) ? " = ISD::BUILTIN_OP_END" : ""},\n");
		os.AppendF($"}};\n\nstatic constexpr unsigned GENERATED_OPCODE_END = {mGroups.Back.mName} + 1;\n");
	}

	/// Appends the types that differ between hardware modes. Returns where each of them starts.
	void AppendTypes(String os, List<(ValueTypeByHwMode type, int offset)> types)
	{
		for (let group in mGroups)
		{
			constraints: for (let constraint in group.mConstraints)
			{
				if ((constraint.mType == null) || constraint.mType.IsSimple)
					continue;
				int position = 0;
				for (; position < types.Count; position++)
				{
					let order = types[position].type.CompareTo(constraint.mType);
					if (order == 0)
						continue constraints;
					if (order > 0)
						break;
				}
				types.Insert(position, (constraint.mType, 0));
			}
		}
		os.AppendF($"static const VTByHwModePair {mTarget.Name}VTByHwModeTable[] = {{\n");
		int offset = 0;
		for (var entry in ref types)
		{
			os.AppendF($"  /* {offset} */ ");
			for (let item in entry.type.mItems)
				os.AppendF($"{{{item.mode}, MVT::{mTarget.mValueTypes.GetName(item.value)}}}, ");
			os.Append('\n');
			entry.offset = offset;
			offset += entry.type.mItems.Count;
		}
		if (types.IsEmpty)
			os.Append("  /* dummy */ {0, MVT::INVALID_SIMPLE_VALUE_TYPE}\n");
		os.Append("};\n\n");
	}

	static StringView GetName(SDTypeConstraint.Kind kind)
	{
		switch (kind)
		{
		case .IsVT: return "SDTCisVT";
		case .IsPtrTy: return "SDTCisPtrTy";
		case .IsInt: return "SDTCisInt";
		case .IsFP: return "SDTCisFP";
		case .IsVec: return "SDTCisVec";
		case .IsSameAs: return "SDTCisSameAs";
		case .IsVTSmallerThanOp: return "SDTCisVTSmallerThanOp";
		case .IsOpSmallerThanOp: return "SDTCisOpSmallerThanOp";
		case .IsEltOfVec: return "SDTCisEltOfVec";
		case .IsSubVecOfVec: return "SDTCisSubVecOfVec";
		case .VecEltIsVT: return "SDTCVecEltisVT";
		case .IsSameNumEltsAs: return "SDTCisSameNumEltsAs";
		case .IsSameSizeAs: return "SDTCisSameSizeAs";
		}
	}

	void AppendConstraint(String os, SDTypeConstraint constraint, List<(ValueTypeByHwMode type, int offset)> types)
	{
		os.AppendF($"{{{GetName(constraint.mKind)}, {constraint.mOperand}, {constraint.mOther}, ");
		// An empty table has one constraint without a type.
		let type = constraint.mType;
		if ((type == null) || type.IsSimple)
		{
			os.AppendF($"0, MVT::{(type == null) ? "INVALID_SIMPLE_VALUE_TYPE" : mTarget.mValueTypes.GetName(type.mItems[0].value)}}}");
			return;
		}
		for (let entry in types)
		{
			if (entry.type.CompareTo(type) == 0)
				os.AppendF($"{type.mItems.Count}, {entry.offset}}}");
		}
	}

	void AppendDescriptor(String os, NodeGroup group, int nameOffset, int constraintsOffset)
	{
		let node = group.mNodes[0];
		os.AppendF($"    {{{node.mResultCount}, {node.mOperandCount}, 0");
		void AppendProperty(SDNodeProperties property, StringView name)
		{
			if (node.mProperties.Has(property))
				os.AppendF($"|1<<{name}");
		}
		AppendProperty(.HasChain, "SDNPHasChain");
		AppendProperty(.OutGlue, "SDNPOutGlue");
		AppendProperty(.InGlue, "SDNPInGlue");
		AppendProperty(.OptInGlue, "SDNPOptInGlue");
		AppendProperty(.Variadic, "SDNPVariadic");
		AppendProperty(.MemOperand, "SDNPMemOperand");
		os.AppendF($", 0{node.mIsStrictFP ? "|1<<SDNFIsStrictFP" : ""}, {node.mTSFlags}, {nameOffset}, {constraintsOffset}, ");
		os.AppendF($"{group.mConstraints.Count}}}, // {group.mName}\n");
	}

	public void Run(String os)
	{
		TableGenBackend.AppendSourceFileHeader(os, "Target SDNode descriptions", mRecords);
		AppendEnum(os);

		let guard = CodeScope.IfDef(os, "GET_SDNODE_DESC");
		defer delete guard;
		let nameSpace = CodeScope.Namespace(os, "llvm");
		defer delete nameSpace;
		let target = mTarget.Name;
		let names = scope StringToOffsetTable();
		let nameOffsets = scope List<int>();
		for (let group in mGroups)
			nameOffsets.Add(names.Add(scope $"{mNamespace}::{group.mName}"));
		names.EmitDefinition(os, scope $"{target}SDNodeNames");
		os.Append('\n');

		let table = scope SequenceToOffsetTable<SDTypeConstraint>();
		for (let group in mGroups)
		{
			if (!group.mConstraints.IsEmpty)
				table.Add(group.mConstraints);
		}
		table.Layout();
		let types = AppendTypes(os, .. scope .());
		os.AppendF($"static const SDTypeConstraint {target}SDTypeConstraints[] = {{\n");
		table.Emit(os, scope (strBuffer, constraint) => AppendConstraint(strBuffer, constraint, types));
		os.Append("};\n\n");

		os.AppendF($"static const SDNodeDesc {target}SDNodeDescs[] = {{\n");
		for (let group in mGroups)
			AppendDescriptor(os, group, nameOffsets[@group.Index], group.mConstraints.IsEmpty ? 0 : table.Get(group.mConstraints));
		os.Append("};\n\n");
		os.AppendF($"static const SDNodeInfo {target}GenSDNodeInfo(\n    /*NumOpcodes=*/{mGroups.Count}, {target}SDNodeDescs, {target}SDNodeNames,\n");
		os.AppendF($"    {target}VTByHwModeTable, {target}SDTypeConstraints);\n");
	}
}
