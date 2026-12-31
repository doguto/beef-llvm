// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of TypePromotionTransaction in llvm/lib/CodeGen/CodeGenPrepare.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// This class provides transaction based operation on the IR.
/// Every change made through this class is recorded in the internal state and
/// can be undone (rollback) until commit is called.
/// CGP does not check if instructions could be speculatively executed when
/// moved. Preserving the original location would pessimize the debugging
/// experience, as well as negatively impact the quality of sample PGO.
class TypePromotionTransaction
{
	/// This represents the common interface of the individual transaction.
	/// Each class implements the logic for doing one specific modification on
	/// the IR via the TypePromotionTransaction.
	public abstract class Action
	{
		/// The Instruction modified.
		protected Instruction mInst;

		/// The constructor performs the related action on the IR.
		protected this(Instruction inst)
		{
			mInst = inst;
		}

		/// Undo the modification done by this action.
		/// When this method is called, the IR must be in the same state as it was
		/// before this action was applied.
		public abstract void Undo();
	}

	/// Utility to remember the position of an instruction.
	class InsertionHandler
	{
		/// The instruction in front, or null for the first one of the block.
		Instruction mPrevInst;
		BasicBlock mBlock;
		/// The first record between the instruction and the next one.
		DbgRecord mBeforeRecord;

		/// Record the position of an instruction.
		public this(Instruction inst)
		{
			mPrevInst = inst.mPrev;
			mBlock = inst.mParent;
			// Record where we would have to re-insert the instruction in the sequence
			// of DbgRecords, if we ended up reinserting.
			if ((inst.mNext != null) && inst.mNext.HasDbgRecords)
				mBeforeRecord = inst.mNext.mDbgRecords[0];
		}

		/// Insert the instruction at the recorded position.
		public void Insert(Instruction inst)
		{
			if (mPrevInst != null)
			{
				if (inst.mParent != null)
					inst.RemoveFromParent();
				inst.InsertAfter(mPrevInst);
			}
			else
			{
				let position = mBlock.FirstInsertionPoint;
				if (inst.mParent != null)
					inst.MoveTo(mBlock, position, false, true);
				else
					mBlock.Insert(inst, position, true);
			}
			// The records that were in front of the instruction are now with the next one.
			let next = inst.mNext;
			if ((next == null) || !next.HasDbgRecords)
				return;
			let count = (mBeforeRecord == null) ? next.mDbgRecords.Count : next.mDbgRecords.IndexOf(mBeforeRecord);
			if (count <= 0)
				return;
			let records = scope List<DbgRecord>();
			for (int i < count)
				records.Add(next.mDbgRecords[i]);
			next.mDbgRecords.RemoveRange(0, count);
			inst.AbsorbDbgRecords(records, true);
		}
	}

	/// Move an instruction before another.
	class InstructionMoveBefore : Action
	{
		/// Original position of the instruction.
		InsertionHandler mPosition ~ delete _;

		public this(Instruction inst, Instruction before) : base(inst)
		{
			mPosition = new .(inst);
			inst.MoveBefore(before);
		}

		/// Move the instruction back to its original position.
		public override void Undo() => mPosition.Insert(mInst);
	}

	/// Set the operand of an instruction with a new value.
	class OperandSetter : Action
	{
		/// Original operand of the instruction.
		Value mOrigin;
		/// Index of the modified instruction.
		int mIndex;

		public this(Instruction inst, int index, Value newVal) : base(inst)
		{
			mIndex = index;
			mOrigin = inst.GetOperand(index);
			inst.SetOperand(index, newVal);
		}

		/// Restore the original value of the instruction.
		public override void Undo() => mInst.SetOperand(mIndex, mOrigin);
	}

	/// Hide the operands of an instruction.
	/// Do as if this instruction was not using any of its operands.
	class OperandsHider : Action
	{
		/// The list of original operands.
		List<Value> mOriginalValues = new .() ~ delete _;

		/// Remove the instruction from the uses of its operands.
		public this(Instruction inst) : base(inst)
		{
			for (int i < inst.NumOperands)
			{
				// Save the current operand.
				let value = inst.GetOperand(i);
				mOriginalValues.Add(value);
				// Set a dummy one.
				inst.SetOperand(i, PoisonValue.Get(value.mType));
			}
		}

		/// Restore the original list of uses.
		public override void Undo()
		{
			for (int i < mOriginalValues.Count)
				mInst.SetOperand(i, mOriginalValues[i]);
		}
	}

	/// Build a truncate, sign extension or zero extension instruction.
	class CastBuilder : Action
	{
		public Value mValue;

		public this(Opcode opcode, Instruction before, Value operand, IRType type) : base(before)
		{
			let builder = scope FoldingBuilder(before);
			if (opcode != .SExt)
				builder.mLocation = null;
			mValue = builder.Cast(opcode, operand, type, "promoted");
		}

		/// Remove the built instruction.
		public override void Undo()
		{
			if (let inst = mValue as Instruction)
				inst.EraseFromParent();
		}
	}

	/// Mutate an instruction to another type.
	class TypeMutator : Action
	{
		/// Record the original type.
		IRType mOriginalType;

		public this(Instruction inst, IRType type) : base(inst)
		{
			mOriginalType = inst.mType;
			inst.mType = type;
		}

		/// Mutate the instruction back to its original type.
		public override void Undo() { mInst.mType = mOriginalType; }
	}

	/// Replace the uses of an instruction by another instruction.
	class UsesReplacer : Action
	{
		/// Keep track of the original uses (pair Instruction, Index).
		List<(Instruction inst, int index)> mOriginalUses = new .() ~ delete _;
		/// Keep track of the debug users.
		List<DbgRecord> mRecords = new .() ~ delete _;
		/// Keep track of the new value so that we can undo it by replacing
		/// instances of the new value with the original value.
		Value mNew;

		/// Replace all the uses of the instruction.
		public this(Instruction inst, Value newValue) : base(inst)
		{
			mNew = newValue;
			// Record the original uses.
			for (let use in inst.Uses)
				mOriginalUses.Add(((Instruction)use.mUser, use.OperandIndex));
			// Record the debug uses separately. They are not in the instruction's
			// use list, but they are replaced by RAUW.
			if (inst.mHasMetadata)
				DebugInfo.FindUsers(inst, mRecords);
			// Now, we can replace the uses.
			inst.ReplaceAllUsesWith(newValue);
		}

		/// Reassign the original uses of Inst to Inst.
		public override void Undo()
		{
			for (let use in mOriginalUses)
				use.inst.SetOperand(use.index, mInst);
			// RAUW has replaced all original uses with references to the new value,
			// including the debug uses. Since we are undoing the replacements,
			// the original debug uses must also be reinstated to maintain the
			// correctness and utility of debug value records.
			for (let record in mRecords)
				record.ReplaceLocationValue(mNew, mInst);
		}
	}

	/// Remove an instruction from the IR.
	class InstructionRemover : Action
	{
		/// Original position of the instruction.
		InsertionHandler mInserter ~ delete _;
		/// Helper structure to hide all the link to the instruction. In other
		/// words, this helps to do as if the instruction was removed.
		OperandsHider mHider ~ delete _;
		/// Keep track of the uses replaced, if any.
		UsesReplacer mReplacer ~ delete _;
		/// Keep track of instructions removed.
		HashSet<Instruction> mRemovedInsts;

		/// Remove all reference of the instruction and optionally replace all its uses.
		/// The instructions removed by this action get into removedInsts.
		/// If the instruction has uses, there must be a new value.
		public this(Instruction inst, HashSet<Instruction> removedInsts, Value newValue) : base(inst)
		{
			mInserter = new .(inst);
			mHider = new .(inst);
			mRemovedInsts = removedInsts;
			if (newValue != null)
				mReplacer = new .(inst, newValue);
			removedInsts.Add(inst);
			// The instructions removed here will be freed after completing
			// optimizeBlock() for all blocks as we need to keep track of the
			// removed instructions during promotion.
			inst.RemoveFromParent();
		}

		/// Resurrect the instruction and reassign it to the proper uses if
		/// new value was provided when build this action.
		public override void Undo()
		{
			mInserter.Insert(mInst);
			mReplacer?.Undo();
			mHider.Undo();
			mRemovedInsts.Remove(mInst);
		}
	}

	/// The ordered list of actions made so far.
	List<Action> mActions = new .() ~ DeleteContainerAndItems!(_);
	HashSet<Instruction> mRemovedInsts;

	public this(HashSet<Instruction> removedInsts)
	{
		mRemovedInsts = removedInsts;
	}

	public void SetOperand(Instruction inst, int index, Value value) => mActions.Add(new OperandSetter(inst, index, value));
	/// The uses go to value unless it is null.
	public void EraseInstruction(Instruction inst, Value value = null) => mActions.Add(new InstructionRemover(inst, mRemovedInsts, value));
	public void ReplaceAllUsesWith(Instruction inst, Value value) => mActions.Add(new UsesReplacer(inst, value));
	public void MutateType(Instruction inst, IRType type) => mActions.Add(new TypeMutator(inst, type));

	Value CreateCast(Opcode opcode, Instruction before, Value operand, IRType type)
	{
		let action = new CastBuilder(opcode, before, operand, type);
		mActions.Add(action);
		return action.mValue;
	}

	public Value CreateTrunc(Instruction operand, IRType type) => CreateCast(.Trunc, operand, operand, type);
	public Value CreateSExt(Instruction before, Value operand, IRType type) => CreateCast(.SExt, before, operand, type);
	public Value CreateZExt(Instruction before, Value operand, IRType type) => CreateCast(.ZExt, before, operand, type);

	/// Get the current restoration point.
	public Action GetRestorationPoint() => mActions.IsEmpty ? null : mActions.Back;

	/// Advocate every changes made in that transaction. Return true if any change
	/// happen.
	public bool Commit()
	{
		let modified = !mActions.IsEmpty;
		ClearAndDeleteItems!(mActions);
		return modified;
	}

	/// Undo all the changes made after the given point.
	public void Rollback(Action point)
	{
		while (!mActions.IsEmpty && (point != mActions.Back))
		{
			let action = mActions.PopBack();
			action.Undo();
			delete action;
		}
	}
}
