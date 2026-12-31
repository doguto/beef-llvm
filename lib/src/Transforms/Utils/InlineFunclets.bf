// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/InlineFunction.cpp: funclets
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Where exceptions go that leave a funclet: a pad, none for the caller, or null if nothing tells.
class UnwindDests
{
	Dictionary<Instruction, Value> mKnown = new .() ~ delete _;

	static Value GetParentPad(Value pad) => ((Instruction)pad).GetOperand(0);
	static bool IsInnerPad(Value user) => (user is CatchSwitchInst) || ((user as Instruction)?.mOpcode == .CleanupPad);

	static void GetHandlers(CatchSwitchInst pad, List<BasicBlock> handlers)
	{
		for (int i = pad.mHasUnwindDest ? 1 : 0; i < pad.NumSuccessors; i++)
			handlers.Add(pad.GetSuccessor(i));
	}

	public void Set(Instruction pad, Value dest) => mKnown[pad] = dest;

	/// Searches the pad and those inside it for something that unwinds out of the pad.
	Value Search(Instruction pad)
	{
		let work = scope List<Instruction>();
		work.Add(pad);
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			Value dest = null;
			if (let catchSwitch = current as CatchSwitchInst)
			{
				if (catchSwitch.mHasUnwindDest)
					dest = catchSwitch.GetSuccessor(0).FirstNonPhi;
				else
				{
					let handlers = scope:: List<BasicBlock>();
					GetHandlers(catchSwitch, handlers);
					for (let handler in handlers)
					{
						if (dest != null)
							break;
						for (let use in handler.FirstNonPhi.Uses)
						{
							if (!IsInnerPad(use.mUser))
								continue;
							let child = (Instruction)use.mUser;
							if (!mKnown.TryGetValue(child, let childDest))
							{
								work.Add(child);
								continue;
							}
							// A pad in a catchpad that does not unwind to the caller stays inside.
							if (childDest is ConstantTokenNone)
							{
								dest = childDest;
								break;
							}
						}
					}
				}
			}
			else
			{
				for (let use in current.Uses)
				{
					let user = use.mUser as Instruction;
					if (user == null)
						continue;
					if (user.mOpcode == .CleanupRet)
					{
						dest = (user.NumSuccessors > 0) ? user.GetSuccessor(0).FirstNonPhi : GetNone(user);
						break;
					}
					Value childDest;
					if (user.mOpcode == .Invoke)
						childDest = ((CallBase)user).UnwindDest.FirstNonPhi;
					else if (IsInnerPad(user))
					{
						if (!mKnown.TryGetValue(user, out childDest))
						{
							work.Add(user);
							continue;
						}
						if (childDest == null)
							continue;
					}
					else
						continue;
					if ((childDest is Instruction) && (GetParentPad(childDest) == current))
						continue;
					dest = childDest;
					break;
				}
			}
			if (dest == null)
				continue;

			// All pads that are left on the way are known now.
			let outer = (dest is Instruction) ? GetParentPad(dest) : null;
			bool found = false;
			for (var left = current; (left != null) && (left != outer); left = GetParentPad(left) as Instruction)
			{
				if (left.mOpcode == .CatchPad)
					continue;
				mKnown[left] = dest;
				found |= left == pad;
			}
			if (found)
				return dest;
		}
		return null;
	}

	static Value GetNone(Instruction inst) => Constant.NullValue(inst.Context.TokenType);

	public Value Get(Instruction start)
	{
		let pad = (start.mOpcode == .CatchPad) ? (Instruction)start.GetOperand(0) : start;
		if (mKnown.TryGetValue(pad, let known))
			return known;
		var dest = Search(pad);
		if (dest != null)
			return dest;
		// Nothing inside tells, so the pads around it decide.
		mKnown[pad] = null;
		var useless = pad;
		for (var outer = GetParentPad(pad) as Instruction; outer != null; outer = GetParentPad(outer) as Instruction)
		{
			if (outer.mOpcode == .CatchPad)
				continue;
			dest = mKnown.TryGetValue(outer, let outerDest) ? outerDest : Search(outer);
			if (dest != null)
				break;
			useless = outer;
			mKnown[outer] = null;
		}
		// The answer holds for all pads that have none of their own.
		let work = scope List<Instruction>();
		work.Add(useless);
		void AddInnerPads(Instruction outer)
		{
			for (let use in outer.Uses)
			{
				if (IsInnerPad(use.mUser))
					work.Add((Instruction)use.mUser);
			}
		}
		while (!work.IsEmpty)
		{
			let current = work.PopBack();
			if (mKnown.TryGetValue(current, let other) && (other != null))
				continue;
			mKnown[current] = dest;
			if (let catchSwitch = current as CatchSwitchInst)
			{
				let handlers = scope:: List<BasicBlock>();
				GetHandlers(catchSwitch, handlers);
				for (let handler in handlers)
					AddInnerPads(handler.FirstNonPhi);
			}
			else
				AddInnerPads(current);
		}
		return dest;
	}
}

extension InlineFunction
{
	/// Why a call in a funclet cannot be inlined, or null.
	static StringView? GetFuncletObstacle(CallBase call, IRFunction callee, IRFunction caller)
	{
		if (caller.Personality == null)
			return null;
		let personality = EHPersonality.Classify(caller.Personality.StripPointerCasts());
		if (!personality.IsScoped || !call.GetOperandBundle("funclet").HasValue)
			return null;
		let pad = GetCallSitePad(call);
		if (personality == .MSVC_CXX)
		{
			// The MSVC runtime cannot catch within a cleanup.
			if (pad.mOpcode == .CleanupPad)
			{
				for (let block in callee.Blocks)
				{
					if (block.FirstNonPhi is CatchSwitchInst)
						return "catch in cleanup funclet";
				}
			}
		}
		else if (personality.IsAsynchronous)
		{
			for (let block in callee.Blocks)
			{
				if (IsPad(block.FirstNonPhi))
					return "SEH in cleanup funclet";
			}
		}
		return null;
	}

	static bool IsPad(Instruction inst) => (inst.mOpcode == .LandingPad) || (inst.mOpcode == .CatchSwitch) || IsFuncletPad(inst);
	static bool IsFuncletPad(Instruction inst) => (inst.mOpcode == .CatchPad) || (inst.mOpcode == .CleanupPad);

	static Instruction GetCallSitePad(CallBase call)
	{
		let bundle = call.GetOperandBundle("funclet");
		if (!bundle.HasValue || (call.Func.Personality == null) ||
			!EHPersonality.Classify(call.Func.Personality.StripPointerCasts()).IsScoped)
			return null;
		return (Instruction)call.GetBundleInput(bundle.Value, 0);
	}

	/// What unwinds to the caller in the copy goes to the pad of the invoke instead.
	void RedirectFunclets()
	{
		let outer = mCall.UnwindDest, site = mCall.mParent;
		let values = scope List<Value>();
		for (var inst = outer.mFirst; inst.mOpcode == .PHI; inst = inst.mNext)
			values.Add(((PHINode)inst).GetValueFor(site));
		void AddIncoming(BasicBlock from)
		{
			var inst = outer.mFirst;
			for (let value in values)
			{
				((PHINode)inst).AddIncoming(value, from);
				inst = inst.mNext;
			}
		}

		let none = Constant.NullValue(mContext.TokenType);
		let dests = scope UnwindDests();
		for (var block = mFirst; block != null; block = block.mNext)
		{
			let end = block.Terminator;
			if ((end.mOpcode == .CleanupRet) && (end.NumSuccessors == 0))
			{
				let pad = (Instruction)end.GetOperand(0);
				let copy = new Instruction(.CleanupRet, mContext.VoidType, pad, outer);
				copy.InsertBefore(end);
				end.EraseFromParent();
				AddIncoming(block);
				// It was where the callee's caller took over; users of the memo rely on that.
				dests.Set(pad, none);
			}
			let catchSwitch = block.FirstNonPhi as CatchSwitchInst;
			if ((catchSwitch == null) || catchSwitch.mHasUnwindDest)
				continue;
			Value dest = none;
			if (let parent = catchSwitch.GetOperand(0) as Instruction)
			{
				// It never unwinds to the caller if the pad around it goes elsewhere.
				dest = dests.Get(parent);
				if ((dest != null) && !(dest is ConstantTokenNone))
					continue;
			}
			let copy = new CatchSwitchInst(catchSwitch.mType, catchSwitch.GetOperand(0));
			copy.mHasUnwindDest = true;
			for (int i < catchSwitch.NumSuccessors)
				copy.AddOperand(catchSwitch.GetSuccessor(i));
			copy.AddOperand(outer);
			copy.InsertBefore(catchSwitch);
			dests.Set(copy, dest);
			// Uses up a number, as upstream does by creating the copy with the name of the original.
			if (catchSwitch.HasName)
				mCaller.mSymbols.SetName(copy, scope $"{catchSwitch.Name}");
			Local.TakeName(copy, catchSwitch);
			catchSwitch.ReplaceAllUsesWith(copy);
			catchSwitch.EraseFromParent();
			AddIncoming(block);
		}
		if (mCode.mContainsCalls)
		{
			for (var block = mFirst; block != null; block = block.mNext)
			{
				if (SplitAtThrowingCall(block, outer, dests))
					AddIncoming(block);
			}
		}
		outer.RemovePredecessor(site, true);
	}

	/// Puts the copy into the funclet that the call is in.
	void EnterFunclet(Instruction pad, bool unwindsLocally)
	{
		for (var block = mFirst; block != null; block = block.mNext)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || call.GetOperandBundle("funclet").HasValue)
					continue;
				let called = call.Callee.StripPointerCasts() as IRFunction;
				if ((called != null) && called.IsIntrinsic && call.DoesNotThrow && !called.Name.StartsWith("llvm.objc."))
					continue;
				let copy = call.CloneWithoutBundles();
				for (int i < call.NumOperandBundles)
				{
					let bundle = call.GetOperandBundleAt(i);
					let inputs = scope:: List<Value>();
					for (int j < bundle.mCount)
						inputs.Add(call.GetBundleInput(bundle, j));
					copy.AddBundle(bundle.mTag, inputs);
				}
				copy.AddBundle("funclet", scope:: Value[](pad));
				copy.InsertBefore(call);
				Local.TakeName(copy, call);
				call.ReplaceAllUsesWith(copy);
				call.EraseFromParent();
			}
			let end = block.Terminator;
			if ((end.mOpcode == .CleanupRet) && (end.NumSuccessors == 0) && unwindsLocally)
				Local.ChangeToUnreachable(end);
			let own = block.FirstNonPhi;
			if (((own is CatchSwitchInst) || IsFuncletPad(own)) && (own.GetOperand(0) is ConstantTokenNone))
				own.SetOperand(0, pad);
		}
	}
}
