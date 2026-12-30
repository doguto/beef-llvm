// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/GlobalISelMatchTable.h and GlobalISelMatchTable.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

/// A check of an instruction or of one of its operands.
abstract class PredicateMatcher
{
	/// Those that come first are tried first.
	public enum Kind
	{
		// Of instructions
		Opcode,
		OperandCount,
		ImmediatePredicate,
		Immediate,
		AtomicOrdering,
		MemorySize,
		MemoryVsLLTSize,
		MemoryAddressSpace,
		MemoryAlignment,
		VectorSplatImmediate,
		NoUse,
		OneUse,
		GenericPredicate,
		MIFlags,
		// Of operands
		LeafPredicate,
		SameOperand,
		ComplexPattern,
		IntrinsicID,
		ComparePredicate,
		Instruction,
		Integer,
		LiteralInteger,
		LLT,
		PointerToAny,
		RegisterBank,
		BasicBlock,
		RecordNamedOperand,
		RecordRegisterType
	}

	public readonly Kind mKind;
	/// The number of the instruction in the rule.
	public readonly int mInstruction;
	/// The operand, or -1.
	public readonly int mOperand;

	public this(Kind kind, int instruction, int operand = -1)
	{
		mKind = kind;
		mInstruction = instruction;
		mOperand = operand;
	}

	/// Adds the code for the check to a table.
	public abstract void Emit(MatchTable table);

	/// Whether C++ code uses operands that other predicates have found, so that this has to come last.
	public bool DependsOnOperands => mKind == .GenericPredicate;
	public bool RecordsOperand => mKind == .RecordNamedOperand;

	/// Whether another predicate checks the same kind of property at the same place.
	public bool HasSameSubject(PredicateMatcher other) => (mKind == other.mKind) && (mInstruction == other.mInstruction) && (mOperand == other.mOperand);

	/// Whether a predicate with the same subject expects the same.
	protected virtual bool ExpectsSame(PredicateMatcher other) => true;

	public bool IsIdentical(PredicateMatcher other) => HasSameSubject(other) && ExpectsSame(other);

	/// Whether the predicate compares with a single number, which allows a jump table.
	public virtual bool HasValue => false;
	public virtual int GetValue(String name) => Runtime.FatalError("The predicate has no value");

	/// How many functions that render operands the predicate returns.
	public virtual int RendererCount => 0;

	/// Whether the kind of a predicate is more important. A nested G_CONSTANT is less important than an integer as it is more general.
	protected static bool HasMoreImportantKind(PredicateMatcher a, PredicateMatcher b)
	{
		let aInstruction = a as InstructionOperandMatcher, bInstruction = b as InstructionOperandMatcher;
		let isConstantA = (aInstruction != null) && aInstruction.mMatcher.OpcodeMatcher.IsConstant;
		let isConstantB = (bInstruction != null) && bInstruction.mMatcher.OpcodeMatcher.IsConstant;
		if ((aInstruction != null) && (bInstruction != null))
			return !isConstantA && isConstantB;
		if (isConstantA && ((b.mKind == .Integer) || (b.mKind == .LiteralInteger)))
			return false;
		if (isConstantB && ((a.mKind == .Integer) || (a.mKind == .LiteralInteger)))
			return true;
		return a.mKind < b.mKind;
	}

	public virtual bool IsMoreImportantThan(PredicateMatcher other) => HasMoreImportantKind(this, other);

	/// Begins the code of a check with the instruction and the operand.
	protected MatchTable Begin(MatchTable table, StringView opcode, StringView operandName = "Op")
	{
		table.Opcode(opcode).Field("MI", mInstruction);
		return (mOperand >= 0) ? table.Field(operandName, mOperand) : table;
	}

	/// The same for checks that have an opcode for operands of the root.
	protected MatchTable BeginMaybeRoot(MatchTable table, StringView opcode)
	{
		if (mInstruction == 0)
			return table.Opcode(scope $"GIM_Root{opcode}").Field("Op", mOperand);
		return Begin(table, scope $"GIM_{opcode}");
	}

	/// Appends the enumerator for the C++ code of a fragment.
	public static void AppendPredicateEnumerator(TreePredicateFn predicate, String strBuffer)
	{
		strBuffer.Append("GICXXPred_");
		strBuffer.Append(predicate.HasGISelCode ? "MI" : predicate.HasGISelLeafCode ? "MO" : predicate.ImmediateTypeIdentifier);
		strBuffer.Append('_');
		predicate.AppendName(strBuffer);
	}
}

// Checks of operands

/// Checks that an operand is the same register as another one.
class SameOperandMatcher : PredicateMatcher
{
	StringView mName;
	OperandMatcher mOther;
	bool mIgnoresCopies;

	public this(int instruction, int operand, StringView name, OperandMatcher other, bool ignoresCopies) : base(.SameOperand, instruction, operand)
	{
		mName = name;
		mOther = other;
		mIgnoresCopies = ignoresCopies;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (SameOperandMatcher)other;
		return (mOther.mIndex == same.mOther.mIndex) && (mName == same.mName);
	}

	public override void Emit(MatchTable table)
	{
		Begin(table, mIgnoresCopies ? "GIM_CheckIsSameOperandIgnoreCopies" : "GIM_CheckIsSameOperand", "OpIdx")
			.Field("OtherMI", mOther.mInstruction.mNumber).Field("OtherOpIdx", mOther.mIndex).End();
	}
}

/// Checks the type of an operand.
class LLTOperandMatcher : PredicateMatcher
{
	public readonly LLTCodeGen mType;
	KnownTypes mTypes;

	public this(int instruction, int operand, LLTCodeGen type, KnownTypes types) : base(.LLT, instruction, operand)
	{
		mType = type;
		mTypes = types;
		types.Add(type);
	}

	protected override bool ExpectsSame(PredicateMatcher other) => (mType <=> ((LLTOperandMatcher)other).mType) == 0;

	public override bool HasValue => true;

	public override int GetValue(String name)
	{
		mType.AppendEnumerator(name);
		return mTypes.GetNumber(mType);
	}

	public override void Emit(MatchTable table) => BeginMaybeRoot(table, "CheckType").Comment("Type").Type(.(mType)).End();
}

/// Checks that an operand is a pointer to any address space, as patterns don't tell which one they mean.
class PointerToAnyOperandMatcher : PredicateMatcher
{
	/// The bits of the pointer, or 0 if the subtarget knows them.
	int mSize;

	public this(int instruction, int operand, int size) : base(.PointerToAny, instruction, operand)
	{
		mSize = size;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mSize == ((PointerToAnyOperandMatcher)other).mSize;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckPointerToAny").Field("SizeInBits", mSize).End();
}

/// Keeps an operand for the C++ code of a predicate.
class RecordNamedOperandMatcher : PredicateMatcher
{
	int mIndex;
	StringView mName;

	public this(int instruction, int operand, int index, StringView name) : base(.RecordNamedOperand, instruction, operand)
	{
		mIndex = index;
		mName = name;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (RecordNamedOperandMatcher)other;
		return (mIndex == same.mIndex) && (mName == same.mName);
	}

	public override void Emit(MatchTable table) => Begin(table, "GIM_RecordNamedOperand").Field("StoreIdx", mIndex).Comment(scope $"Name : {mName}").End();
}

/// Keeps the type of an operand.
class RecordRegisterTypeMatcher : PredicateMatcher
{
	int mTemporary;

	public this(int instruction, int operand, int temporary) : base(.RecordRegisterType, instruction, operand)
	{
		mTemporary = temporary;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mTemporary == ((RecordRegisterTypeMatcher)other).mTemporary;
	public override void Emit(MatchTable table) => Begin(table, "GIM_RecordRegType").Comment("TempTypeIdx").Integer(1, mTemporary).End();
}

/// Matches an operand with a C++ function.
class ComplexPatternOperandMatcher : PredicateMatcher
{
	Record mDef;
	int mRenderer;

	public this(int instruction, int operand, Record def, int renderer) : base(.ComplexPattern, instruction, operand)
	{
		mDef = def;
		mRenderer = renderer;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => false;
	public override int RendererCount => 1;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckComplexPattern").Comment("Renderer").Integer(2, mRenderer).Named(2, scope $"GICP_{mDef.Name}").End();
}

/// Checks that a register can have a class.
class RegisterBankOperandMatcher : PredicateMatcher
{
	CodeGenRegisterClass mClass;

	public this(int instruction, int operand, CodeGenRegisterClass cls) : base(.RegisterBank, instruction, operand)
	{
		mClass = cls;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mClass.mDef == ((RegisterBankOperandMatcher)other).mClass.mDef;
	public override void Emit(MatchTable table) => BeginMaybeRoot(table, "CheckRegBankForClass").Comment("RC").Named(2, mClass.AppendQualifiedIdName(.. scope .())).End();
}

/// Checks that an operand is a basic block or an immediate.
class SimpleOperandMatcher : PredicateMatcher
{
	public this(int instruction, int operand, Kind kind) : base(kind, instruction, operand)
	{
	}

	public override void Emit(MatchTable table) => Begin(table, (mKind == .Immediate) ? "GIM_CheckIsImm" : "GIM_CheckIsMBB").End();
}

/// Checks that an operand is a register with a certain constant, or the constant itself.
class IntegerOperandMatcher : PredicateMatcher
{
	int64 mValue;

	public this(int instruction, int operand, int64 value, bool isLiteral) : base(isLiteral ? .LiteralInteger : .Integer, instruction, operand)
	{
		mValue = value;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mValue == ((IntegerOperandMatcher)other).mValue;

	public override void Emit(MatchTable table)
	{
		let isShort = (mKind == .Integer) && ((int8)mValue == mValue);
		Begin(table, (mKind == .LiteralInteger) ? "GIM_CheckLiteralInt" : isShort ? "GIM_CheckConstantInt8" : "GIM_CheckConstantInt").Integer(isShort ? 1 : 8, mValue).End();
	}
}

/// Checks the predicate of a comparison.
class ComparePredicateMatcher : PredicateMatcher
{
	StringView mName;

	public this(int instruction, int operand, StringView name) : base(.ComparePredicate, instruction, operand)
	{
		mName = name;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mName == ((ComparePredicateMatcher)other).mName;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckCmpPredicate").Comment("Predicate").Named(2, "CmpInst", mName).End();
}

class IntrinsicIDMatcher : PredicateMatcher
{
	CodeGenIntrinsic mIntrinsic;

	public this(int instruction, int operand, CodeGenIntrinsic intrinsic) : base(.IntrinsicID, instruction, operand)
	{
		mIntrinsic = intrinsic;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mIntrinsic == ((IntrinsicIDMatcher)other).mIntrinsic;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckIntrinsicID").Named(2, "Intrinsic", mIntrinsic.mEnumName).End();
}

/// Checks an operand with the C++ code of a fragment.
class OperandPredicateMatcher : PredicateMatcher
{
	TreePredicateFn mPredicate;

	public this(int instruction, int operand, Kind kind, TreePredicateFn predicate) : base(kind, instruction, operand)
	{
		mPredicate = predicate;
	}

	// Upstream doesn't compare the predicates of leaves.
	protected override bool ExpectsSame(PredicateMatcher other) => (mKind == .LeafPredicate) || (mPredicate.mFragment == ((OperandPredicateMatcher)other).mPredicate.mFragment);

	public override void Emit(MatchTable table)
	{
		Begin(table, (mKind == .LeafPredicate) ? "GIM_CheckLeafOperandPredicate" : "GIM_CheckImmOperandPredicate", "MO")
			.Comment("Predicate").Named(2, AppendPredicateEnumerator(mPredicate, .. scope .())).End();
	}
}

/// Checks the instruction that defines an operand.
class InstructionOperandMatcher : PredicateMatcher
{
	public InstructionMatcher mMatcher;
	bool mIgnoresCopies;

	public this(int instruction, int operand, InstructionMatcher matcher, bool ignoresCopies) : base(.Instruction, instruction, operand)
	{
		mMatcher = matcher;
		mIgnoresCopies = ignoresCopies;
	}

	public override int RendererCount => mMatcher.RendererCount;

	public override void Emit(MatchTable table)
	{
		table.Opcode(mIgnoresCopies ? "GIM_RecordInsnIgnoreCopies" : "GIM_RecordInsn").Field("DefineMI", mMatcher.mNumber).Field("MI", mInstruction)
			.Field("OpIdx", mOperand).Comment(scope $"MIs[{mMatcher.mNumber}]").End();
		mMatcher.Emit(table);
	}

	public override bool IsMoreImportantThan(PredicateMatcher other)
	{
		if (HasMoreImportantKind(this, other))
			return true;
		if (HasMoreImportantKind(other, this))
			return false;
		let instruction = other as InstructionOperandMatcher;
		return (instruction != null) && mMatcher.IsMoreImportantThan(instruction.mMatcher);
	}
}

// Checks of instructions

class OpcodeMatcher : PredicateMatcher
{
	public readonly CodeGenInstruction mOpcode;
	/// Another opcode that can stand instead, or null.
	public readonly CodeGenInstruction mAlternative;

	public this(int instruction, CodeGenInstruction opcode, CodeGenInstruction alternative = null) : base(.Opcode, instruction)
	{
		mOpcode = opcode;
		mAlternative = alternative;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (OpcodeMatcher)other;
		return (mOpcode == same.mOpcode) && (mAlternative == same.mAlternative);
	}

	public override bool HasValue => mAlternative == null;

	public override int GetValue(String name)
	{
		mOpcode.AppendQualifiedName(name);
		return mOpcode.mEnumValue;
	}

	public override void Emit(MatchTable table)
	{
		Begin(table, (mAlternative == null) ? "GIM_CheckOpcode" : "GIM_CheckOpcodeIsEither").Named(2, mOpcode.mNamespace, mOpcode.Name);
		if (mAlternative != null)
			table.Named(2, mAlternative.mNamespace, mAlternative.Name);
		table.End();
	}

	/// Opcodes are sorted by name to make the output nicer.
	public override bool IsMoreImportantThan(PredicateMatcher other)
	{
		if (HasMoreImportantKind(this, other))
			return true;
		if (HasMoreImportantKind(other, this))
			return false;
		let opcode = other as OpcodeMatcher;
		return (opcode != null) && (StringView.Compare(mOpcode.Name, opcode.mOpcode.Name, false) < 0);
	}

	public bool IsConstant => (mAlternative == null) && (mOpcode.Name == "G_CONSTANT");
}

class OperandCountMatcher : PredicateMatcher
{
	public enum Check
	{
		case Equal, AtMost, AtLeast;
	}

	int mCount;
	Check mCheck;

	public this(int instruction, int count, Check check = .Equal) : base(.OperandCount, instruction)
	{
		mCount = count;
		mCheck = check;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (OperandCountMatcher)other;
		return (mCount == same.mCount) && (mCheck == same.mCheck);
	}

	public override void Emit(MatchTable table)
	{
		Begin(table, (mCheck == .Equal) ? "GIM_CheckNumOperands" : (mCheck == .AtMost) ? "GIM_CheckNumOperandsLE" : "GIM_CheckNumOperandsGE").Field("Expected", mCount).End();
	}
}

/// Checks the value of a constant with the C++ code of a fragment.
class ImmediatePredicateMatcher : PredicateMatcher
{
	TreePredicateFn mPredicate;

	public this(int instruction, TreePredicateFn predicate) : base(.ImmediatePredicate, instruction)
	{
		mPredicate = predicate;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mPredicate.mFragment == ((ImmediatePredicateMatcher)other).mPredicate.mFragment;

	public override void Emit(MatchTable table)
	{
		Begin(table, scope $"GIM_Check{mPredicate.ImmediateTypeIdentifier}ImmPredicate").Comment("Predicate").Named(2, AppendPredicateEnumerator(mPredicate, .. scope .())).End();
	}
}

class AtomicOrderingMatcher : PredicateMatcher
{
	public enum Check
	{
		case Exactly, OrStronger, WeakerThan;
	}

	StringView mOrdering;
	Check mCheck;

	public this(int instruction, StringView ordering, Check check = .Exactly) : base(.AtomicOrdering, instruction)
	{
		mOrdering = ordering;
		mCheck = check;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (AtomicOrderingMatcher)other;
		return (mOrdering == same.mOrdering) && (mCheck == same.mCheck);
	}

	public override void Emit(MatchTable table)
	{
		Begin(table, (mCheck == .Exactly) ? "GIM_CheckAtomicOrdering" : (mCheck == .OrStronger) ? "GIM_CheckAtomicOrderingOrStrongerThan" : "GIM_CheckAtomicOrderingWeakerThan")
			.Comment("Order").Named(1, scope $"(uint8_t)AtomicOrdering::{mOrdering}").End();
	}
}

/// Checks how many bytes the first memory operand has.
class MemorySizeMatcher : PredicateMatcher
{
	int mSize;

	public this(int instruction, int size) : base(.MemorySize, instruction)
	{
		mSize = size;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mSize == ((MemorySizeMatcher)other).mSize;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckMemorySizeEqualTo").Field("MMO", 0).Comment("Size").Integer(4, mSize).End();
}

class MemoryAddressSpaceMatcher : PredicateMatcher
{
	List<int> mAddressSpaces = new .() ~ delete _;

	public this(int instruction, Span<int> addressSpaces) : base(.MemoryAddressSpace, instruction)
	{
		mAddressSpaces.AddRange(addressSpaces);
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (MemoryAddressSpaceMatcher)other;
		if (mAddressSpaces.Count != same.mAddressSpaces.Count)
			return false;
		for (int i < mAddressSpaces.Count)
		{
			if (mAddressSpaces[i] != same.mAddressSpaces[i])
				return false;
		}
		return true;
	}

	public override void Emit(MatchTable table)
	{
		Begin(table, "GIM_CheckMemoryAddressSpace").Field("MMO", 0).Comment("NumAddrSpace").Integer(1, mAddressSpaces.Count);
		for (let space in mAddressSpaces)
			table.Field("AddrSpace", space);
		table.End();
	}
}

class MemoryAlignmentMatcher : PredicateMatcher
{
	int mAlignment;

	public this(int instruction, int alignment) : base(.MemoryAlignment, instruction)
	{
		mAlignment = alignment;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mAlignment == ((MemoryAlignmentMatcher)other).mAlignment;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckMemoryAlignment").Field("MMO", 0).Comment("MinAlign").Integer(1, mAlignment).End();
}

/// Compares the size of the first memory operand with that of the first operand's type.
class MemoryVsLLTSizeMatcher : PredicateMatcher
{
	bool mIsLess;

	public this(int instruction, bool isLess) : base(.MemoryVsLLTSize, instruction)
	{
		mIsLess = isLess;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mIsLess == ((MemoryVsLLTSizeMatcher)other).mIsLess;
	public override void Emit(MatchTable table) => Begin(table, mIsLess ? "GIM_CheckMemorySizeLessThanLLT" : "GIM_CheckMemorySizeEqualToLLT").Field("MMO", 0).Field("OpIdx", 0).End();
}

/// Checks that an instruction builds a vector whose bits are all zero or all one.
class VectorSplatImmediateMatcher : PredicateMatcher
{
	bool mIsAllOnes;

	public this(int instruction, bool isAllOnes) : base(.VectorSplatImmediate, instruction)
	{
		mIsAllOnes = isAllOnes;
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mIsAllOnes == ((VectorSplatImmediateMatcher)other).mIsAllOnes;
	public override void Emit(MatchTable table) => Begin(table, mIsAllOnes ? "GIM_CheckIsBuildVectorAllOnes" : "GIM_CheckIsBuildVectorAllZeros").End();
}

/// Checks that the result isn't used, or only once.
class UseCountMatcher : PredicateMatcher
{
	public this(int instruction, Kind kind) : base(kind, instruction)
	{
	}

	public override void Emit(MatchTable table) => Begin(table, (mKind == .NoUse) ? "GIM_CheckHasNoUse" : "GIM_CheckHasOneUse").End();
}

/// Checks an instruction with C++ code.
class GenericPredicateMatcher : PredicateMatcher
{
	String mEnumerator = new .() ~ delete _;

	public this(int instruction, StringView enumerator) : base(.GenericPredicate, instruction)
	{
		mEnumerator.Append(enumerator);
	}

	public this(int instruction, TreePredicateFn predicate) : this(instruction, AppendPredicateEnumerator(predicate, .. scope .()))
	{
	}

	protected override bool ExpectsSame(PredicateMatcher other) => mEnumerator == ((GenericPredicateMatcher)other).mEnumerator;
	public override void Emit(MatchTable table) => Begin(table, "GIM_CheckCxxInsnPredicate").Comment("FnId").Named(2, mEnumerator).End();
}

/// Checks that flags are set, or that they are not.
class MIFlagsMatcher : PredicateMatcher
{
	/// The flags with | in between.
	String mFlags = new .() ~ delete _;
	bool mIsNot;

	public this(int instruction, Span<StringView> flags, bool isNot = false) : base(.MIFlags, instruction)
	{
		let sorted = scope List<StringView>();
		sorted.AddRange(flags);
		sorted.Sort(scope (a, b) => StringView.Compare(a, b, false));
		mFlags.Join(" | ", sorted.GetEnumerator());
		mIsNot = isNot;
	}

	protected override bool ExpectsSame(PredicateMatcher other)
	{
		let same = (MIFlagsMatcher)other;
		return (mFlags == same.mFlags) && (mIsNot == same.mIsNot);
	}

	public override void Emit(MatchTable table) => Begin(table, mIsNot ? "GIM_MIFlagsNot" : "GIM_MIFlags").Named(4, mFlags).End();
}
