// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/CloneFunction.cpp: CloneAndPruneFunctionInto
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// A map whose results follow: when a copy is replaced, the map has the replacement, and null when it is erased.
class TrackingValueMap : ValueMap, IValueHandle
{
	Dictionary<Value, List<Value>> mKeys = new .() ~ DeleteDictionaryAndValues!(_);

	public ~this()
	{
		for (let value in mKeys.Keys)
			value.Context.RemoveHandle(value, this);
	}

	void Track(Value from, Value to)
	{
		if ((to == null) || (to is Constant))
			return;
		if (mKeys.TryAdd(to, ?, var keys))
		{
			*keys = new .();
			to.Context.AddHandle(to, this);
		}
		(*keys).Add(from);
	}

	public override void Set(Value from, Value to)
	{
		if (mValues.TryGetValue(from, let old) && (old == to))
			return;
		mValues[from] = to;
		Track(from, to);
	}

	public void OnValueChange(Value value, Value replacement)
	{
		if (!(mKeys.GetAndRemove(value) case .Ok(let entry)))
			return;
		value.Context.RemoveHandle(value, this);
		for (let from in entry.value)
		{
			// The entry may refer to something else by now.
			if (mValues[from] != value)
				continue;
			mValues[from] = replacement;
			Track(from, replacement);
		}
		delete entry.value;
	}
}

/// What the caller of the copying may want to know about the copy.
class ClonedCodeInfo
{
	/// The code has a call that is not an intrinsic for debugging.
	public bool mContainsCalls;
	public bool mContainsMemProfMetadata;
	/// The code has an alloca that is not in the entry block or whose size varies.
	public bool mContainsDynamicAllocas;
	/// Copies of calls with operand bundles.
	public List<WeakValue> mBundleCalls = new .() ~ DeleteContainerAndItems!(_);
	/// The copy each instruction had at first.
	public Dictionary<Value, Value> mOriginal = new .() ~ delete _;

	/// The copy was replaced by something simpler.
	public bool IsSimplified(Value from, Value to) => !mOriginal.TryGetValue(from, let copy) || (copy != to);
}

static class CloneFunction
{
	class Cloner
	{
		public IRFunction mTo, mFrom;
		public ValueMap mMap;
		public StringView mSuffix;
		public ClonedCodeInfo mInfo;
		public bool mIsStrict;

		// Debug records between the last copied instruction and the next one.
		void CloneRecordsUpTo(ref Instruction cursor, Instruction copy, Instruction inst)
		{
			for (; cursor != inst; cursor = cursor.mNext)
				Cloning.CloneRecords(cursor, copy);
			Cloning.CloneRecords(inst, copy);
			cursor = inst.mNext;
		}

		void Note(Instruction inst, Instruction copy)
		{
			if (mInfo == null)
				return;
			mInfo.mOriginal[inst] = copy;
			if (((inst as CallBase)?.NumOperandBundles ?? 0) != 0)
				mInfo.mBundleCalls.Add(new .(copy));
		}

		public void CloneBlock(BasicBlock block, Instruction start, List<BasicBlock> worklist)
		{
			if (mMap.Find(block) != null)
				return;
			let copy = new BasicBlock(block.Context);
			mTo.Insert(copy, null);
			if (block.HasName)
				copy.SetName(scope $"{block.Name}{mSuffix}");
			mMap.Set(block, copy);
			// It is only legal to clone a function if a block address within that function is never referenced outside of the function. Given that, we want to
			// map block addresses from the old function to block addresses in the clone. (This is different from the generic ValueMapper implementation, which
			// generates an invalid blockaddress when cloning a function.)
			if (block.HasAddressTaken)
			{
				let address = block.Context.GetBlockAddress(mFrom, block);
				for (let use in address.Uses)
				{
					if (use.mUser is Constant)
						Runtime.FatalError(scope $"copying block '{block.Name}' of '{mFrom.Name}', of which the address is part of a constant, is not supported yet");
				}
				mMap.Set(address, block.Context.GetBlockAddress(mTo, copy));
			}

			let end = block.Terminator;
			bool hasCalls = false, hasMemProf = false, hasDynamicAllocas = false, hasStaticAllocas = false;
			var cursor = start;
			for (var inst = start; inst != end; inst = inst.mNext)
			{
				if ((inst as CallBase)?.IntrinsicID == .FakeUse)
					continue;
				let result = CloneInstruction(inst);
				copy.Insert(result);
				if (mIsStrict && (result.mOpcode == .Call))
					((CallBase)result).AddFnAttr(.StrictFP);
				// Phi nodes have to wait until all blocks are there.
				if (result.mOpcode != .PHI)
				{
					mMap.Remap(result);
					let constant = ConstantFolding.ConstantFoldInstruction(result, mTo.mModule.mDataLayout);
					if ((constant != null) && Local.IsTriviallyDead(result))
					{
						mMap.Set(inst, constant);
						result.EraseFromParent();
						continue;
					}
				}
				if (inst.HasName)
					result.SetName(scope:: $"{inst.Name}{mSuffix}");
				else if (mIsStrict && (result.mOpcode != inst.mOpcode))
					result.SetName(".strict");
				mMap.Set(inst, result);
				if ((inst.mOpcode == .Call) && (((CallBase)inst).IntrinsicID != .Pseudoprobe))
				{
					hasCalls = true;
					hasMemProf |= (inst.GetMetadata((.)MDKind.MemProf) != null) || (inst.GetMetadata((.)MDKind.CallSite) != null);
				}
				CloneRecordsUpTo(ref cursor, result, inst);
				Note(inst, result);
				if (let alloca = inst as AllocaInst)
				{
					if (alloca.GetOperand(0) is ConstantInt)
						hasStaticAllocas = true;
					else
						hasDynamicAllocas = true;
				}
			}

			BasicBlock target = null;
			if (((end.mOpcode == .Br) && (end.NumSuccessors == 2)) || (end.mOpcode == .Switch))
			{
				let condition = mMap.Map(end.GetOperand(0)) as ConstantInt;
				if (condition != null)
				{
					if (end.mOpcode == .Br)
						target = end.GetSuccessor(condition.IsNullValue ? 1 : 0);
					else
					{
						// The default is the first successor.
						target = end.GetSuccessor(end.FindCaseValue(condition) + 1);
					}
				}
			}
			Instruction last;
			if (target != null)
			{
				last = new Instruction(.Br, block.Context.VoidType, target);
				copy.Insert(last);
				last.DebugLoc = end.DebugLoc;
				mMap.Set(end, last);
				worklist.Add(target);
				CloneRecordsUpTo(ref cursor, last, end);
			}
			else
			{
				last = end.Clone();
				copy.Insert(last);
				if (end.HasName)
					last.SetName(scope:: $"{end.Name}{mSuffix}");
				CloneRecordsUpTo(ref cursor, last, end);
				mMap.Set(end, last);
				Note(end, last);
				block.GetSuccessors(worklist);
			}

			if (mInfo != null)
			{
				mInfo.mContainsCalls |= hasCalls;
				mInfo.mContainsMemProfMetadata |= hasMemProf;
				mInfo.mContainsDynamicAllocas |= hasDynamicAllocas || (hasStaticAllocas && !block.IsEntry);
			}
		}

		/// In a function that depends on the floating-point environment, operations have to say that they do not.
		Instruction CloneInstruction(Instruction inst)
		{
			if (mIsStrict)
			{
				let name = GetConstrainedIntrinsic(inst);
				if (name.HasValue)
					return CreateConstrained(inst, name.Value);
			}
			return inst.Clone();
		}

		/// Instead of cloning the instruction, a call to a constrained intrinsic is created. It is not in a block.
		Instruction CreateConstrained(Instruction inst, StringView name)
		{
			let context = inst.Context;
			let intrinsic = Intrinsic.Lookup(scope $"llvm.experimental.constrained.{name}");
			// The first arguments of constrained intrinsics are the same as the operands of the original instruction.
			let args = scope List<Value>();
			for (int i < (inst.mOpcode == .Call) ? ((CallBase)inst).mNumArgs : inst.NumOperands)
				args.Add(inst.GetOperand(i));
			if (inst.mOpcode == .FCmp)
				args.Add(context.GetMetadataValue(context.GetMDString(((CmpInst)inst).mPredicate.Name)));
			// The last arguments of a constrained intrinsic are metadata that represent rounding mode (absents in some intrinsics) and exception behavior. The
			// inlined function uses default settings.
			switch (name)
			{
			case "fcmp", "fpext", "fptosi", "fptoui", "ceil", "floor", "lround", "llround", "maxnum", "minnum", "maximum", "minimum", "round", "roundeven", "trunc":
			default: args.Add(context.GetMetadataValue(context.GetMDString("round.tonearest")));
			}
			args.Add(context.GetMetadataValue(context.GetMDString("fpexcept.ignore")));
			let types = scope List<IRType>();
			for (let arg in args)
				types.Add(arg.mType);
			let overloads = scope List<IRType>();
			let type = context.GetFunction(inst.mType, types, false);
			if (!intrinsic.MatchSignature(type, overloads))
				Runtime.FatalError(scope $"wrong types for {intrinsic.mName}");
			return new CallBase(.Call, type, intrinsic.Declare(mTo.mModule, params overloads), args);
		}

		static StringView? GetConstrainedIntrinsic(Instruction inst)
		{
			switch (inst.mOpcode)
			{
			case .FAdd: return "fadd";
			case .FSub: return "fsub";
			case .FMul: return "fmul";
			case .FDiv: return "fdiv";
			case .FRem: return "frem";
			case .FCmp: return "fcmp";
			case .FPExt: return "fpext";
			case .FPTrunc: return "fptrunc";
			case .SIToFP: return "sitofp";
			case .UIToFP: return "uitofp";
			case .FPToSI: return "fptosi";
			case .FPToUI: return "fptoui";
			case .Call:
				let intrinsic = ((CallBase)inst).IntrinsicBase;
				if (!intrinsic.StartsWith("llvm."))
					return null;
				let name = scope $"llvm.experimental.constrained.{intrinsic.Substring(5)}";
				return (Intrinsic.Lookup(name)?.mName == name) ? intrinsic.Substring(5) : null;
			default: return null;
			}
		}
	}

	/// Appends a copy of a function's body to another function. The map gives values for the arguments, which may be constants:
	/// code that cannot be reached with them is left out. Adds the returns of the copy to a list.
	public static void CloneAndPruneInto(IRFunction to, IRFunction from, ValueMap map, List<Instruction> returns, StringView suffix, ClonedCodeInfo info = null)
	{
		let cloner = scope Cloner() { mTo = to, mFrom = from, mMap = map, mSuffix = suffix, mInfo = info, mIsStrict = to.HasFnAttribute(.StrictFP) };
		let worklist = scope List<BasicBlock>();
		cloner.CloneBlock(from.mFirst, from.mFirst.mFirst, worklist);
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			cloner.CloneBlock(block, block.mFirst, worklist);
		}

		// Blocks get the order of the original. All of them are known now, so terminators can refer to them.
		let phis = scope List<PHINode>();
		for (let block in from.Blocks)
		{
			let copy = (BasicBlock)map.Find(block);
			if (copy == null)
				continue;
			if (copy.mNext != null)
			{
				to.Unlink(copy);
				to.Insert(copy, null);
			}
			for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
				phis.Add((PHINode)inst);
			map.Remap(copy.Terminator);
		}
		ResolvePhis(phis, map);
		SimplifyCopies(to, from, map);

		let first = (BasicBlock)map.Find(from.mFirst);
		for (var block = first; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				if (inst.mDbgRecords == null)
					continue;
				for (let record in inst.mDbgRecords)
					RemapRecord(record, map);
			}
		}
		for (var block = first; block != null; block = block.mNext)
			Local.ConstantFoldTerminator(block);
		DeleteUnreachable(first);
		MergeBlocks(first, returns);
	}

	/// Local values without a copy make the location of a record unknown.
	static void RemapRecord(DbgRecord record, ValueMap map)
	{
		if (record.IsLabel)
			return;
		bool IsLost(Value value) => ((value is Instruction) || (value is Argument)) && (map.Find(value) == null);
		if (record.IsAssign)
		{
			let address = (record.Address as ValueAsMetadata)?.Value;
			if ((address != null) && IsLost(address))
				record.SetArg(4, address.Context.GetValueMetadata(address.Context.GetPoison(address.mType)));
		}
		for (let value in record.GetLocationValues(.. scope .()))
		{
			if (IsLost(value))
			{
				record.KillLocation();
				break;
			}
		}
		map.Remap(record);
	}

	static void ResolvePhis(List<PHINode> phis, ValueMap map)
	{
		for (int next = 0; next < phis.Count; )
		{
			let oldBlock = phis[next].mParent;
			let block = (BasicBlock)map.Find(oldBlock);
			let incoming = phis[next].NumIncoming;
			for (; (next < phis.Count) && (phis[next].mParent == oldBlock); next++)
			{
				let phi = (PHINode)map.Find(phis[next]);
				for (int i = incoming - 1; i >= 0; i--)
				{
					let pred = (BasicBlock)map.Find(phi.GetIncomingBlock(i));
					if (pred == null)
					{
						phi.RemoveIncoming(i);
						continue;
					}
					phi.SetIncomingValue(i, map.Map(phi.GetIncomingValue(i)));
					phi.SetIncomingBlock(i, pred);
				}
			}

			// Folded terminators may have fewer edges here than there are entries.
			let preds = block.GetPredecessors(.. scope .());
			if (preds.Count != ((PHINode)block.mFirst).NumIncoming)
			{
				let counts = scope Dictionary<BasicBlock, int>();
				for (let pred in preds)
				{
					counts.TryAdd(pred, ?, var count);
					(*count)++;
				}
				let seen = scope Dictionary<BasicBlock, int>();
				for (var inst = block.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
				{
					let phi = (PHINode)inst;
					seen.Clear();
					for (int i = phi.NumIncoming - 1; i >= 0; i--)
					{
						let pred = phi.GetIncomingBlock(i);
						if (counts.TryGetValue(pred, let count))
						{
							// Entries of a cleared dictionary keep their values.
							if (seen.TryAdd(pred, ?, var found))
								*found = 0;
							if (*found < count)
							{
								(*found)++;
								continue;
							}
						}
						phi.RemoveIncoming(i);
					}
				}
			}

			if (((PHINode)block.mFirst).NumIncoming == 0)
			{
				var old = oldBlock.mFirst;
				while (block.mFirst.mOpcode == .PHI)
				{
					let phi = block.mFirst;
					let poison = phi.Context.GetPoison(phi.mType);
					phi.ReplaceAllUsesWith(poison);
					map.Set(old, poison);
					phi.EraseFromParent();
					old = old.mNext;
				}
			}
		}
	}

	/// Simplifies the copies in the order of the original, now that phi nodes are complete.
	static void SimplifyCopies(IRFunction to, IRFunction from, ValueMap map)
	{
		// Returns are still those of the copied function, and what the other one promises about its result does not hold for them.
		let context = to.mModule.mContext;
		let attributes = to.mAttributes.mRet;
		to.mAttributes.mRet = Verifier.WithoutTypeIncompatible(attributes, from.ReturnType, true, context);
		let query = SimplifyQuery(to.mModule.mDataLayout);
		for (let block in from.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let copy = map.Find(inst) as Instruction;
				if (copy == null)
					continue;
				let value = InstructionSimplify.Simplify(copy, query);
				if (value == null)
					continue;
				copy.ReplaceAllUsesWith(value);
				if (Local.IsTriviallyDead(copy))
					copy.EraseFromParent();
				else
					map.Set(inst, copy);
			}
		}
		to.mAttributes.mRet = attributes;
	}

	static void DeleteUnreachable(BasicBlock first)
	{
		let reachable = scope HashSet<BasicBlock>();
		let worklist = scope List<BasicBlock>();
		worklist.Add(first);
		while (!worklist.IsEmpty)
		{
			let block = worklist.PopBack();
			if (reachable.Add(block))
				block.GetSuccessors(worklist);
		}
		let dead = scope List<BasicBlock>();
		for (var block = first; block != null; block = block.mNext)
		{
			if (!reachable.Contains(block))
				dead.Add(block);
		}
		BasicBlockUtils.DeleteDeadBlocks(dead);
	}

	static void MergeBlocks(BasicBlock first, List<Instruction> returns)
	{
		for (var block = first; block != null; )
		{
			let end = block.Terminator;
			let next = ((end.mOpcode == .Br) && (end.NumSuccessors == 1)) ? end.GetSuccessor(0) : null;
			if ((next == null) || (next.SinglePredecessor == null) || HasAddressTaken(next))
			{
				block = block.mNext;
				continue;
			}
			end.EraseFromParent();
			next.ReplaceAllUsesWith(block);
			next.MoveTail(next.mFirst, block);
			next.EraseFromParent();
		}
		for (var block = first; block != null; block = block.mNext)
		{
			if (block.Terminator.mOpcode == .Ret)
				returns.Add(block.Terminator);
		}
	}

	static bool HasAddressTaken(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if (use.mUser is BlockAddress)
				return true;
		}
		return false;
	}
}
