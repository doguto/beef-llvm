// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of SDTypeConstraint and SDNodeInfo of llvm/utils/TableGen/Common/CodeGenDAGPatterns.cpp,
// of llvm/utils/TableGen/Basic/SDNodeProperties.cpp and of ComplexPattern of llvm/utils/TableGen/Common/CodeGenTarget.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// The properties of nodes, as bits.
enum SDNodeProperties
{
	case None = 0;
	case Commutative = 1;
	case Associative = 2;
	case HasChain = 4;
	case OutGlue = 8;
	case InGlue = 0x10;
	case OptInGlue = 0x20;
	case MayLoad = 0x40;
	case MayStore = 0x80;
	case SideEffect = 0x100;
	case MemOperand = 0x200;
	case Variadic = 0x400;

	/// Reads the field Properties of a node or an intrinsic.
	public static Self Parse(Record def)
	{
		Self properties = .None;
		for (let property in def.GetListOfDefs("Properties", .. scope .()))
		{
			let value = Get(property.Name);
			if (value == .None)
				def.mRecords.mDiag.Fatal(def.mLocs, scope $"Unknown SD Node property '{property.Name}' on node '{def.Name}'!");
			properties |= value;
		}
		return properties;
	}

	public static Self Get(StringView name)
	{
		switch (name)
		{
		case "SDNPCommutative": return .Commutative;
		case "SDNPAssociative": return .Associative;
		case "SDNPHasChain": return .HasChain;
		case "SDNPOutGlue": return .OutGlue;
		case "SDNPInGlue": return .InGlue;
		case "SDNPOptInGlue": return .OptInGlue;
		case "SDNPMayLoad": return .MayLoad;
		case "SDNPMayStore": return .MayStore;
		case "SDNPSideEffect": return .SideEffect;
		case "SDNPMemOperand": return .MemOperand;
		case "SDNPVariadic": return .Variadic;
		default: return .None;
		}
	}

	public bool Has(Self property) => (this & property) != .None;
}

/// A pattern that C++ code of the target matches.
class ComplexPattern
{
	public Record mDef;
	public Record mType;
	public int mOperandCount;
	public StringView mSelectFunction;
	public List<Record> mRootNodes = new .() ~ delete _;
	public SDNodeProperties mProperties;
	public int mComplexity;
	public bool mWantsRoot;
	public bool mWantsParent;

	public this(Record def)
	{
		mDef = def;
		mType = def.GetDef("Ty");
		mOperandCount = def.GetInt("NumOperands");
		mSelectFunction = def.GetString("SelectFunc");
		def.GetListOfDefs("RootNodes", mRootNodes);
		mComplexity = def.GetInt("Complexity");
		if (mComplexity == -1)
			mComplexity = mOperandCount * 3;
		for (let property in def.GetListOfDefs("Properties", .. scope .()))
		{
			let value = SDNodeProperties.Get(property.Name);
			if ((value == .None) || value.Has(.Commutative | .Associative | .OutGlue | .InGlue))
				def.mRecords.mDiag.Fatal(def.mLocs, scope $"Unsupported SD Node property '{property.Name}' on ComplexPattern '{def.Name}'!");
			mProperties |= value;
		}
		mWantsRoot = def.GetBit("WantsRoot");
		mWantsParent = def.GetBit("WantsParent");
	}
}

/// What a node demands of the types of one of its results or operands.
struct SDTypeConstraint
{
	public enum Kind
	{
		IsVT,
		IsPtrTy,
		IsInt,
		IsFP,
		IsVec,
		IsSameAs,
		IsVTSmallerThanOp,
		IsOpSmallerThanOp,
		IsEltOfVec,
		IsSubVecOfVec,
		VecEltIsVT,
		IsSameNumEltsAs,
		IsSameSizeAs
	}

	public Kind mKind;
	/// Results come before operands.
	public int mOperand;
	/// The operand to compare with.
	public int mOther;
	/// The type for IsVT and VecEltIsVT.
	public ValueTypeByHwMode mType;

	public this(Record def, CodeGenTarget target)
	{
		let diag = def.mRecords.mDiag;
		let types = target.mValueTypes;
		mOperand = def.GetInt("OperandNum");
		mOther = 0;
		mType = null;
		if (def.IsSubClassOf("SDTCisVT"))
		{
			mKind = .IsVT;
			mType = target.GetValueType(def.GetDef("VT"));
			for (let item in mType.mItems)
			{
				if (item.value == types.mVoid)
					diag.Fatal(def.mLocs, "Cannot use 'Void' as type to SDTCisVT");
			}
		}
		else if (def.IsSubClassOf("SDTCisPtrTy"))
			mKind = .IsPtrTy;
		else if (def.IsSubClassOf("SDTCisInt"))
			mKind = .IsInt;
		else if (def.IsSubClassOf("SDTCisFP"))
			mKind = .IsFP;
		else if (def.IsSubClassOf("SDTCisVec"))
			mKind = .IsVec;
		else if (def.IsSubClassOf("SDTCisSameAs"))
		{
			mKind = .IsSameAs;
			mOther = def.GetInt("OtherOperandNum");
		}
		else if (def.IsSubClassOf("SDTCisVTSmallerThanOp"))
		{
			mKind = .IsVTSmallerThanOp;
			mOther = def.GetInt("OtherOperandNum");
		}
		else if (def.IsSubClassOf("SDTCisOpSmallerThanOp"))
		{
			mKind = .IsOpSmallerThanOp;
			mOther = def.GetInt("BigOperandNum");
		}
		else if (def.IsSubClassOf("SDTCisEltOfVec"))
		{
			mKind = .IsEltOfVec;
			mOther = def.GetInt("OtherOpNum");
		}
		else if (def.IsSubClassOf("SDTCisSubVecOfVec"))
		{
			mKind = .IsSubVecOfVec;
			mOther = def.GetInt("OtherOpNum");
		}
		else if (def.IsSubClassOf("SDTCVecEltisVT"))
		{
			mKind = .VecEltIsVT;
			mType = target.GetValueType(def.GetDef("VT"));
			for (let item in mType.mItems)
			{
				if (types.mVectors[item.value])
					diag.Fatal(def.mLocs, "Cannot use vector type as SDTCVecEltisVT");
				if (!types.mIntegers[item.value] && !types.mFloats[item.value])
					diag.Fatal(def.mLocs, "Must use integer or floating point type as SDTCVecEltisVT");
			}
		}
		else if (def.IsSubClassOf("SDTCisSameNumEltsAs"))
		{
			mKind = .IsSameNumEltsAs;
			mOther = def.GetInt("OtherOperandNum");
		}
		else if (def.IsSubClassOf("SDTCisSameSizeAs"))
		{
			mKind = .IsSameSizeAs;
			mOther = def.GetInt("OtherOperandNum");
		}
		else
			diag.Fatal(def.mLocs, scope $"Unrecognized SDTypeConstraint '{def.Name}'!\n");
	}

	/// Finds the node for an operand number, and which of its results is meant.
	static (TreePatternNode node, int result) GetOperand(int operand, TreePatternNode node, SDNodeInfo info, TreePattern pattern)
	{
		if (operand < info.mResultCount)
			return (node, operand);
		let child = operand - info.mResultCount;
		if (child >= node.mChildren.Length)
			pattern.mPatterns.mRecords.mDiag.Fatal(scope $"Invalid operand number in type constraint {operand}{node.ToString(pattern.mPatterns.mTypes, .. scope .())}");
		return (node.mChildren[child], 0);
	}

	/// Narrows down the types around a node. Whether anything has changed.
	public bool Apply(TreePatternNode node, SDNodeInfo info, TreePattern pattern)
	{
		if (pattern.mHasError)
			return false;
		let patterns = pattern.mPatterns;
		let infer = patterns.mInfer;
		let target = GetOperand(mOperand, node, info, pattern);
		ref TypeSetByHwMode type = ref target.node.mTypes[target.result];
		switch (mKind)
		{
		case .IsVT:
			return target.node.UpdateType(target.result, patterns.GetTypes(mType), pattern);
		case .IsPtrTy:
			return target.node.UpdateType(target.result, patterns.mLegalPointers, pattern);
		case .IsInt:
			return infer.EnforceInteger(pattern, ref type);
		case .IsFP:
			return infer.EnforceFloat(pattern, ref type);
		case .IsVec:
			return infer.EnforceVector(pattern, ref type);
		case .VecEltIsVT:
			return infer.EnforceElementType(pattern, ref type, mType);
		default:
		}

		if (mKind == .IsVTSmallerThanOp)
		{
			let def = target.node.LeafDef;
			if ((def == null) || !def.IsSubClassOf("ValueType"))
			{
				pattern.Error(scope $"{node.mOperator.Name} expects a VT operand!");
				return false;
			}
			var small = patterns.GetTypes(patterns.GetValueType(def));
			let other = GetOperand(mOther, node, info, pattern);
			return infer.EnforceSmallerThan(pattern, ref small, ref other.node.mTypes[other.result], true);
		}

		let other = GetOperand(mOther, node, info, pattern);
		ref TypeSetByHwMode otherType = ref other.node.mTypes[other.result];
		switch (mKind)
		{
		case .IsSameAs:
			let changed = target.node.UpdateType(target.result, otherType, pattern);
			return other.node.UpdateType(other.result, type, pattern) | changed;
		case .IsOpSmallerThanOp:
			return infer.EnforceSmallerThan(pattern, ref type, ref otherType);
		case .IsEltOfVec:
			return infer.EnforceElementType(pattern, ref otherType, ref type);
		case .IsSubVecOfVec:
			return infer.EnforceSubVector(pattern, ref otherType, ref type);
		case .IsSameNumEltsAs:
			return infer.EnforceSameElementCount(pattern, ref otherType, ref type);
		case .IsSameSizeAs:
			return infer.EnforceSameSize(pattern, ref otherType, ref type);
		default:
			Runtime.FatalError("Invalid ConstraintType!");
		}
	}

	public static int operator<=>(Self a, Self b) => Compare(a, b);

	/// Orders constraints. The same order for the same kinds of constraints, whatever node they belong to.
	public static int Compare(SDTypeConstraint a, SDTypeConstraint b)
	{
		if (a.mOperand != b.mOperand)
			return a.mOperand <=> b.mOperand;
		if (a.mKind != b.mKind)
			return a.mKind <=> b.mKind;
		return (a.mType != null) ? a.mType.CompareTo(b.mType) : (a.mOther <=> b.mOther);
	}
}

/// A kind of node of the selection DAG.
class SDNodeInfo
{
	public Record mDef;
	public StringView mEnumName;
	public StringView mClassName;
	public int mResultCount;
	/// -1 if there can be any number.
	public int mOperandCount;
	public SDNodeProperties mProperties;
	public bool mIsStrictFP;
	public uint32 mTSFlags;
	public List<SDTypeConstraint> mConstraints = new .() ~ delete _;

	public this(Record def, CodeGenTarget target)
	{
		mDef = def;
		mEnumName = def.GetString("Opcode");
		mClassName = def.GetString("SDClass");
		let profile = def.GetDef("TypeProfile");
		mResultCount = profile.GetInt("NumResults");
		mOperandCount = profile.GetInt("NumOperands");
		mProperties = .Parse(def);
		mIsStrictFP = def.GetBit("IsStrictFP");
		let flags = def.GetBits("TSFlags").ToIntInit();
		if (flags == null)
			def.mRecords.mDiag.Fatal(def.mLocs, "Invalid TSFlags");
		mTSFlags = (.)flags.mValue;
		for (let constraint in profile.GetListOfDefs("Constraints", .. scope .()))
			mConstraints.Add(.(constraint, target));
	}

	public bool ApplyConstraints(TreePatternNode node, TreePattern pattern)
	{
		bool changed = false;
		for (let constraint in mConstraints)
			changed |= constraint.Apply(node, this, pattern);
		return changed;
	}

	/// The type of the only result if the constraints leave just one, or else MVT::Other.
	public int32 GetKnownType(ValueTypes types)
	{
		for (let constraint in mConstraints)
		{
			if (constraint.mOperand >= mResultCount)
				continue;
			if ((constraint.mKind == .IsVT) && constraint.mType.IsSimple)
				return constraint.mType.mItems[0].value;
			if (constraint.mKind == .IsPtrTy)
				return types.mPointer;
		}
		return types.mOther;
	}
}
