// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/Common/GlobalISel/GlobalISelMatchTable.h and GlobalISelMatchTable.cpp
using System;
using System.Collections;
using BeefLLVM.TableGen;

namespace bltblgen;

// Operands of new instructions

/// Adds an operand to an instruction.
abstract class OperandRenderer
{
	/// The number of the new instruction.
	public int mInstruction;

	public abstract void Emit(MatchTable table, RuleMatcher rule);

	protected MatchTable Begin(MatchTable table, StringView opcode) => table.Opcode(opcode).Field("InsnID", mInstruction);

	/// Begins the code of a copy from an instruction that was matched.
	protected MatchTable BeginCopy(MatchTable table, StringView opcode, InstructionMatcher source) => table.Opcode(opcode).Field("NewInsnID", mInstruction).Field("OldInsnID", source.mNumber);

	/// Appends a register with its namespace.
	public static MatchTable AddRegister(MatchTable table, Record reg) => table.Named(2, (reg.GetValue("Namespace") != null) ? reg.GetString("Namespace") : "", reg.Name);

	protected static MatchTable AddImmediate(MatchTable table, int instruction, StringView name, int64 value)
	{
		let isShort = (int8)value == value;
		return table.Opcode(isShort ? "GIR_AddImm8" : "GIR_AddImm").Field("InsnID", instruction).Comment(name).Integer(isShort ? 1 : 8, value);
	}
}

/// Copies an operand of an instruction that was matched.
class CopyRenderer : OperandRenderer
{
	public readonly StringView mName;

	public this(StringView name)
	{
		Runtime.Assert(!name.IsEmpty);
		mName = name;
	}

	public static void Emit(MatchTable table, int instruction, OperandMatcher source, StringView name)
	{
		let old = source.mInstruction.mNumber;
		if (!source.mIsVariadic && (instruction == 0) && (old == 0))
			table.Opcode("GIR_RootToRootCopy");
		else
			table.Opcode(source.mIsVariadic ? "GIR_CopyRemaining" : "GIR_Copy").Field("NewInsnID", instruction).Field("OldInsnID", old);
		table.Field("OpIdx", source.mIndex).Comment(name).End();
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => Emit(table, mInstruction, rule.GetOperand(mName), mName);
}

/// Copies the register that a physical register is read from.
class CopyPhysRegRenderer : OperandRenderer
{
	Record mReg;

	public this(Record reg)
	{
		mReg = reg;
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => CopyRenderer.Emit(table, mInstruction, rule.GetPhysRegOperand(mReg), mReg.Name);
}

/// Copies an operand, or adds a register that reads as zero if the operand is the constant 0.
class CopyOrAddZeroRegRenderer : OperandRenderer
{
	StringView mName;
	Record mZeroRegister;

	public this(StringView name, Record zeroRegister)
	{
		mName = name;
		mZeroRegister = zeroRegister;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		let source = rule.GetOperand(mName);
		AddRegister(BeginCopy(table, "GIR_CopyOrAddZeroReg", source.mInstruction).Field("OpIdx", source.mIndex), mZeroRegister).Comment(mName).End();
	}
}

/// Adds the value of a constant that was matched.
class CopyConstantRenderer : OperandRenderer
{
	StringView mName;
	bool mIsFloat;

	public this(StringView name, bool isFloat)
	{
		mName = name;
		mIsFloat = isFloat;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		BeginCopy(table, mIsFloat ? "GIR_CopyFConstantAsFPImm" : "GIR_CopyConstantAsSImm", rule.GetInstruction(mName)).Comment(mName).End();
	}
}

/// Copies a part of a register.
class CopySubRegRenderer : OperandRenderer
{
	StringView mName;
	CodeGenSubRegIndex mSubReg;

	public this(StringView name, CodeGenSubRegIndex subReg)
	{
		mName = name;
		mSubReg = subReg;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		let source = rule.GetOperand(mName);
		BeginCopy(table, "GIR_CopySubReg", source.mInstruction).Field("OpIdx", source.mIndex).Comment("SubRegIdx").Integer(2, mSubReg.mEnumValue).Comment(mName).End();
	}
}

/// Adds a physical register.
class AddRegisterRenderer : OperandRenderer
{
	Record mReg;
	bool mIsDef;
	bool mIsDead;

	public this(Record reg, bool isDef = false, bool isDead = false)
	{
		mReg = reg;
		mIsDef = isDef;
		mIsDead = isDead;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		Begin(table, "GIR_AddRegister");
		if (mReg.Name != "zero_reg")
			AddRegister(table, mReg);
		else
		{
			let classes = rule.mContext.mTarget.RegBank.mRegClasses;
			table.Named(2, classes.IsEmpty ? "" : classes[0].mNamespace, "NoRegister");
		}
		table.Comment("AddRegisterRegFlags");
		if (mIsDef)
			table.Named(2, mIsDead ? "RegState::Define | RegState::Dead" : "RegState::Define").End();
		else
			table.Integer(2, 0).End();
	}
}

/// Adds a new virtual register that connects new instructions.
class TempRegRenderer : OperandRenderer
{
	int mNumber;
	bool mIsDef;
	CodeGenSubRegIndex mSubReg;
	bool mIsDead;

	public this(int number, bool isDef = false, CodeGenSubRegIndex subReg = null, bool isDead = false)
	{
		mNumber = number;
		mIsDef = isDef;
		mSubReg = subReg;
		mIsDead = isDead;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		let hasFlags = mIsDef || (mSubReg != null);
		Begin(table, (mSubReg != null) ? "GIR_AddTempSubRegister" : hasFlags ? "GIR_AddTempRegister" : "GIR_AddSimpleTempRegister").Field("TempRegID", mNumber);
		if (hasFlags)
		{
			table.Comment("TempRegFlags");
			if (mIsDef)
				table.Named(2, mIsDead ? "RegState::Define|RegState::Dead" : "RegState::Define");
			else
				table.Integer(2, 0);
			if (mSubReg != null)
				table.Named(2, mSubReg.AppendQualifiedName(.. scope .()));
		}
		table.End();
	}
}

/// Adds an integer. With a type it is a ConstantInt.
class ImmediateRenderer : OperandRenderer
{
	int64 mValue;
	LLTCodeGenOrTempType? mType;

	public this(int64 value)
	{
		mValue = value;
	}

	public this(int64 value, LLTCodeGenOrTempType type, KnownTypes types)
	{
		mValue = value;
		mType = type;
		if (!type.IsTemporary)
			types.Add(type.mType);
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		if (mType.HasValue)
			Begin(table, "GIR_AddCImm").Comment("Type").Type(mType.Value).Comment("Imm").Integer(8, mValue).End();
		else
			AddImmediate(table, mInstruction, "Imm", mValue).End();
	}
}

/// Adds the number of a subregister index.
class SubRegIndexRenderer : OperandRenderer
{
	CodeGenSubRegIndex mIndex;

	public this(CodeGenSubRegIndex index)
	{
		mIndex = index;
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => AddImmediate(table, mInstruction, "SubRegIndex", mIndex.mEnumValue).End();
}

/// Adds operands with a function that matched an operand returned.
class ComplexPatternRenderer : OperandRenderer
{
	StringView mName;
	int mRenderer;
	/// The only operand to add, or -1 for all.
	int mSubOperand;
	CodeGenSubRegIndex mSubReg;

	public this(StringView name, int renderer, int subOperand = -1, CodeGenSubRegIndex subReg = null)
	{
		mName = name;
		mRenderer = renderer;
		mSubOperand = subOperand;
		mSubReg = subReg;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		Begin(table, (mSubOperand < 0) ? "GIR_ComplexRenderer" : (mSubReg != null) ? "GIR_ComplexSubOperandSubRegRenderer" : "GIR_ComplexSubOperandRenderer")
			.Comment("RendererID").Integer(2, mRenderer);
		if (mSubOperand >= 0)
			table.Field("SubOperand", mSubOperand);
		if (mSubReg != null)
			table.Comment("SubRegIdx").Integer(2, mSubReg.mEnumValue);
		table.Comment(mName).End();
	}
}

class IntrinsicIDRenderer : OperandRenderer
{
	CodeGenIntrinsic mIntrinsic;

	public this(CodeGenIntrinsic intrinsic)
	{
		mIntrinsic = intrinsic;
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => table.Opcode("GIR_AddIntrinsicID").Field("MI", mInstruction).Named(2, "Intrinsic", mIntrinsic.mEnumName).End();
}

/// Adds operands with a C++ function for an instruction or for one of its operands.
class CustomRenderer : OperandRenderer
{
	Record mDef;
	StringView mName;
	bool mIsOfOperand;

	public this(Record def, StringView name, bool isOfOperand)
	{
		mDef = def;
		mName = name;
		mIsOfOperand = isOfOperand;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		if (mIsOfOperand)
		{
			let source = rule.GetOperand(mName);
			Begin(table, "GIR_CustomOperandRenderer").Field("OldInsnID", source.mInstruction.mNumber).Field("OpIdx", source.mIndex).Comment("OperandRenderer");
		}
		else
			Begin(table, "GIR_CustomRenderer").Field("OldInsnID", rule.GetInstruction(mName).mNumber).Comment("Renderer");
		table.Named(2, scope $"GICR_{mDef.GetString("RendererFn")}").Comment(mName).End();
	}
}

// Actions

/// Something to do when a rule matches.
abstract class MatchAction
{
	/// Adds checks for whether the action is possible.
	public virtual void EmitPredicates(MatchTable table)
	{
	}

	public abstract void Emit(MatchTable table, RuleMatcher rule);

	/// Adds the last action of a rule. Returns whether its code ends the rule, too.
	public virtual bool EmitLast(MatchTable table, RuleMatcher rule)
	{
		Emit(table, rule);
		return false;
	}
}

/// Tells in a comment which pattern the rule comes from.
class DebugCommentAction : MatchAction
{
	String mText = new .() ~ delete _;

	public this(StringView text)
	{
		mText.Set(text);
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => table.Comment(mText).End();
}

/// Builds an instruction, or changes the opcode of an old one if that is enough.
class BuildMIAction : MatchAction
{
	public readonly int mNumber;
	public readonly CodeGenInstruction mOpcode;
	List<OperandRenderer> mRenderers = new .() ~ delete _;
	/// Whether the root becomes this instruction.
	bool mMutatesRoot;
	List<Record> mDeadImplicitDefs = new .() ~ delete _;
	public List<InstructionMatcher> mCopiedFlags = new .() ~ delete _;
	public List<StringView> mSetFlags = new .() ~ delete _;
	public List<StringView> mUnsetFlags = new .() ~ delete _;

	public this(int number, CodeGenInstruction opcode)
	{
		mNumber = number;
		mOpcode = opcode;
	}

	public void Add(OperandRenderer renderer)
	{
		renderer.mInstruction = mNumber;
		mRenderers.Add(renderer);
	}

	public void SetDeadImplicitDef(Record reg)
	{
		if (!mDeadImplicitDefs.Contains(reg))
			mDeadImplicitDefs.Add(reg);
	}

	/// Whether all operands are copies of those of the root, in the same order.
	bool CanMutate(RuleMatcher rule)
	{
		let root = rule.Root;
		if (root.HasVariadicOperand || (mRenderers.Count != root.mOperands.Count))
			return false;
		for (int i < mRenderers.Count)
		{
			let copy = mRenderers[i] as CopyRenderer;
			if (copy == null)
				return false;
			let source = rule.GetOperand(copy.mName);
			if ((source.mInstruction != root) || (source.mIndex != i))
				return false;
		}
		return true;
	}

	/// Changes the root into this instruction if possible.
	public void ChooseInstructionToMutate(RuleMatcher rule)
	{
		if (!rule.mCanMutateRoot || !CanMutate(rule))
			return;
		rule.mCanMutateRoot = false;
		mMutatesRoot = true;
	}

	void EmitFlags(MatchTable table)
	{
		for (let instruction in mCopiedFlags)
			table.Opcode("GIR_CopyMIFlags").Field("InsnID", mNumber).Field("OldInsnID", instruction.mNumber).End();
		if (!mSetFlags.IsEmpty)
			table.Opcode("GIR_SetMIFlags").Field("InsnID", mNumber).Named(4, (scope String())..Join(" | ", mSetFlags.GetEnumerator())).End();
		if (!mUnsetFlags.IsEmpty)
			table.Opcode("GIR_UnsetMIFlags").Field("InsnID", mNumber).Named(4, (scope String())..Join(" | ", mUnsetFlags.GetEnumerator())).End();
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		if (mMutatesRoot)
		{
			table.Opcode("GIR_MutateOpcode").Field("InsnID", mNumber).Field("RecycleInsnID", 0).Comment("Opcode").Named(2, mOpcode.mNamespace, mOpcode.Name).End();
			for (let reg in mOpcode.mImplicitDefs)
			{
				OperandRenderer.AddRegister(table.Opcode("GIR_AddImplicitDef").Field("InsnID", mNumber), reg);
				if (mDeadImplicitDefs.Contains(reg))
					table.Named(2, "RegState", "Dead").End();
				else
					table.Integer(2, 0).End();
			}
			for (let reg in mOpcode.mImplicitUses)
				OperandRenderer.AddRegister(table.Opcode("GIR_AddImplicitUse").Field("InsnID", mNumber), reg).End();
			EmitFlags(table);
			rule.TryErase(0);
			return;
		}

		if (mNumber == 0)
			table.Opcode("GIR_BuildRootMI");
		else
			table.Opcode("GIR_BuildMI").Field("InsnID", mNumber);
		table.Comment("Opcode").Named(2, mOpcode.mNamespace, mOpcode.Name).End();
		for (let renderer in mRenderers)
			renderer.Emit(table, rule);
		for (int i < mOpcode.mImplicitDefs.Count)
		{
			let reg = mOpcode.mImplicitDefs[i];
			if (!mDeadImplicitDefs.Contains(reg))
				continue;
			let nameSpace = (reg.GetValue("Namespace") != null) ? reg.GetString("Namespace") : "";
			table.Opcode("GIR_SetImplicitDefDead").Field("InsnID", mNumber).Field(scope $"OpIdx for {nameSpace}::{reg.Name}", i).End();
		}
		if ((mOpcode.mMayLoad == true) || (mOpcode.mMayStore == true))
		{
			table.Opcode("GIR_MergeMemOperands").Field("InsnID", mNumber).Comment("NumInsns").Integer(1, rule.mInstructions.Count).Comment("MergeInsnID's");
			for (int i < rule.mInstructions.Count)
				table.Number(i);
			table.End();
		}
		EmitFlags(table);
	}
}

/// Builds a constant in a new register.
class BuildConstantAction : MatchAction
{
	int mTemporary;
	int64 mValue;

	public this(int temporary, int64 value)
	{
		mTemporary = temporary;
		mValue = value;
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => table.Opcode("GIR_BuildConstant").Field("TempRegID", mTemporary).Comment("Val").Integer(8, mValue).End();
}

class EraseInstAction : MatchAction
{
	public readonly int mInstruction;

	public this(int instruction)
	{
		mInstruction = instruction;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		if (rule.TryErase(mInstruction))
			table.Opcode("GIR_EraseFromParent").Field("InsnID", mInstruction).End();
	}

	public override bool EmitLast(MatchTable table, RuleMatcher rule)
	{
		if (mInstruction != 0)
			return base.EmitLast(table, rule);
		if (!rule.TryErase(0))
			return false;
		table.Opcode("GIR_EraseRootFromParent_Done", -1).End();
		return true;
	}
}

/// Replaces a register by an operand or a new register.
class ReplaceRegAction : MatchAction
{
	int mOldInstruction, mOldOperand, mNewInstruction, mNewOperand;
	/// The number of the new register, or -1.
	int mTemporary = -1;

	public this(int oldInstruction, int oldOperand, int newInstruction, int newOperand)
	{
		mOldInstruction = oldInstruction;
		mOldOperand = oldOperand;
		mNewInstruction = newInstruction;
		mNewOperand = newOperand;
	}

	public this(int oldInstruction, int oldOperand, int temporary)
	{
		mOldInstruction = oldInstruction;
		mOldOperand = oldOperand;
		mTemporary = temporary;
	}

	void EmitOperands(MatchTable table, StringView opcode)
	{
		table.Opcode(opcode).Field("OldInsnID", mOldInstruction).Field("OldOpIdx", mOldOperand);
		if (mTemporary >= 0)
			table.Field("TempRegID", mTemporary).End();
		else
			table.Field("NewInsnId", mNewInstruction).Field("NewOpIdx", mNewOperand).End();
	}

	public override void EmitPredicates(MatchTable table)
	{
		if (mTemporary < 0)
			EmitOperands(table, "GIM_CheckCanReplaceReg");
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => EmitOperands(table, (mTemporary >= 0) ? "GIR_ReplaceRegWithTempReg" : "GIR_ReplaceReg");
}

/// Restricts the operands of a new instruction to the classes of its definition.
class ConstrainToDefinitionAction : MatchAction
{
	int mInstruction;

	public this(int instruction)
	{
		mInstruction = instruction;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		if (mInstruction == 0)
			table.Opcode("GIR_RootConstrainSelectedInstOperands").End();
		else
			table.Opcode("GIR_ConstrainSelectedInstOperands").Field("InsnID", mInstruction).End();
	}
}

/// Restricts one operand to a class.
class ConstrainToRegClassAction : MatchAction
{
	int mInstruction;
	int mOperand;
	CodeGenRegisterClass mClass;

	public this(int instruction, int operand, CodeGenRegisterClass cls)
	{
		mInstruction = instruction;
		mOperand = operand;
		mClass = cls;
	}

	public override void Emit(MatchTable table, RuleMatcher rule)
	{
		table.Opcode("GIR_ConstrainOperandRC").Field("InsnID", mInstruction).Field("Op", mOperand).Named(2, mClass.AppendQualifiedIdName(.. scope .())).End();
	}
}

/// Creates a virtual register.
class MakeTempRegisterAction : MatchAction
{
	LLTCodeGenOrTempType mType;
	int mNumber;

	public this(LLTCodeGenOrTempType type, int number, KnownTypes types)
	{
		mType = type;
		mNumber = number;
		if (!type.IsTemporary)
			types.Add(type.mType);
	}

	public override void Emit(MatchTable table, RuleMatcher rule) => table.Opcode("GIR_MakeTempReg").Field("TempRegID", mNumber).Comment("TypeID").Type(mType).End();
}
