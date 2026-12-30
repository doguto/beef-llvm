// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/GenericConvergenceVerifierImpl.h and llvm/lib/IR/ConvergenceVerifier.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

extension Verifier
{
	ConvergenceVerifier mConvergence = new .(this) ~ delete _;

	/// Checks the tokens that control which threads run convergent operations together.
	class ConvergenceVerifier
	{
		public enum Kind
		{
			None,
			Controlled,
			Uncontrolled
		}

		enum Operation
		{
			None,
			Anchor,
			Entry,
			Loop
		}

		readonly Verifier mVerifier;
		IRFunction mFunc;
		public Kind mKind;
		bool mSawConvergent;
		/// The operation whose token each call uses.
		Dictionary<Instruction, Instruction> mTokens = new .() ~ delete _;

		public this(Verifier verifier)
		{
			mVerifier = verifier;
		}

		public void Reset(IRFunction func)
		{
			mFunc = func;
			mKind = .None;
			mTokens.Clear();
		}

		public void VisitBlock()
		{
			mSawConvergent = false;
		}

		static Operation OperationOf(Instruction inst)
		{
			let call = inst as CallBase;
			switch (call?.CalledFunction?.mIntrinsic?.mName ?? "")
			{
			case "llvm.experimental.convergence.anchor": return .Anchor;
			case "llvm.experimental.convergence.entry": return .Entry;
			case "llvm.experimental.convergence.loop": return .Loop;
			default: return .None;
			}
		}

		mixin Check(bool condition, StringView message, Value subject)
		{
			if (!condition)
			{
				mVerifier.Fail(message, subject);
				return;
			}
		}

		/// The operation that produces the token used by a call, or null if there is none or it is wrong.
		Instruction FindToken(CallBase call)
		{
			let count = CountBundles(call, "convergencectrl");
			if (count == 0)
				return null;
			StringView problem = "";
			Instruction def = null;
			if (count > 1)
				problem = "The 'convergencectrl' bundle can occur at most once on a call";
			else
			{
				for (let bundle in call.mBundles)
				{
					if (bundle.mTag != "convergencectrl")
						continue;
					let token = (bundle.mCount == 1) ? call.GetOperand(bundle.mBegin) : null;
					if ((token == null) || !token.mType.IsToken)
						problem = "The 'convergencectrl' bundle requires exactly one token use.";
					else
					{
						def = token as Instruction;
						if ((def == null) || (OperationOf(def) == .None))
							problem = "Convergence control tokens can only be produced by calls to the convergence control intrinsics.";
					}
				}
			}
			if (!problem.IsEmpty)
			{
				mVerifier.Fail(problem, call);
				return null;
			}
			mTokens[call] = def;
			return def;
		}

		public void VisitCall(CallBase call)
		{
			let operation = OperationOf(call);
			let token = FindToken(call);
			switch (operation)
			{
			case .Entry, .Anchor:
				if (operation == .Entry)
				{
					Check!(mFunc.mAttributes.HasFn(.Convergent), "Entry intrinsic can occur only in a convergent function.", call);
					Check!(call.mParent.IsEntry, "Entry intrinsic can occur only in the entry block.", call);
					Check!(!mSawConvergent, "Entry intrinsic cannot be preceded by a convergent operation in the same basic block.", call);
				}
				Check!(token == null, "Entry or anchor intrinsic cannot have a convergencectrl token operand.", call);
			case .Loop:
				Check!(token != null, "Loop intrinsic must have a convergencectrl token operand.", call);
				Check!(!mSawConvergent, "Loop intrinsic cannot be preceded by a convergent operation in the same basic block.", call);
			case .None:
			}
			let isConvergent = call.HasFnAttr(.Convergent);
			mSawConvergent |= isConvergent;
			let isControlled = (token != null) || (operation != .None);
			if (!isControlled && !isConvergent)
				return;
			Check!(mKind != (isControlled ? Kind.Uncontrolled : Kind.Controlled),
				"Cannot mix controlled and uncontrolled convergence in the same function.", call);
			mKind = isControlled ? .Controlled : .Uncontrolled;
		}

		void CheckToken(DominatorTree dominators, CycleInfo cycles, Dictionary<Cycle, Instruction> hearts, Instruction token, Instruction user,
			List<Instruction> live)
		{
			let block = user.mParent;
			let def = token.mParent;
			Check!(dominators.Dominates(def, block), "Convergence control token must dominate all its uses.", token);
			Check!(live.Contains(token), "Convergence region is not well-nested.", token);
			while (live.Back != token)
				live.PopBack();
			var cycle = cycles.GetCycle(block);
			if ((cycle == null) || (def == block) || cycles.Contains(cycle, def))
				return;
			Check!(OperationOf(user) == .Loop,
				"Convergence token used by an instruction other than llvm.experimental.convergence.loop in a cycle that does not contain the token's definition.", user);
			while ((cycle.mParent != null) && !cycles.Contains(cycle.mParent, def))
				cycle = cycle.mParent;
			Check!(cycle.IsReducible && (cycle.Header == block), "Cycle heart must dominate all blocks in the cycle.", user);
			Check!(hearts.TryAdd(cycle, user), "Two static convergence token uses in a cycle that does not contain either token's definition.", user);
		}

		/// Checks where tokens are used, once the whole function was visited.
		public void Verify(DominatorTree dominators)
		{
			let cycles = scope CycleInfo(mFunc);
			let hearts = scope Dictionary<Cycle, Instruction>();
			let liveIn = scope Dictionary<BasicBlock, List<Instruction>>();
			defer
			{
				for (let tokens in liveIn.Values)
					delete tokens;
			}
			let order = scope List<BasicBlock>();
			GraphUtils.GetReversePostOrder(mFunc.mFirst, order);
			let successors = scope List<BasicBlock>();
			let none = scope List<Instruction>();
			for (let block in order)
			{
				none.Clear();
				let live = liveIn.TryGetValue(block, let tokens) ? tokens : none;
				for (let inst in block.Instructions)
				{
					if (mTokens.TryGetValue(inst, let token))
						CheckToken(dominators, cycles, hearts, token, inst, live);
					if (OperationOf(inst) != .None)
						live.Add(inst);
				}
				successors.Clear();
				block.GetSuccessors(successors);
				for (let successor in successors)
				{
					if (liveIn.TryGetValue(successor, let known))
					{
						if (known != live)
							known.RemoveAll(scope (token) => !live.Contains(token));
						continue;
					}
					let first = new List<Instruction>();
					liveIn[successor] = first;
					for (let token in live)
					{
						if (!dominators.Dominates(token.mParent, successor))
							break;
						first.Add(token);
					}
				}
			}
		}
	}
}
