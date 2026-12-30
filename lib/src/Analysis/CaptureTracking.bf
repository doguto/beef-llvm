// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/CaptureTracking.cpp and llvm/include/llvm/Support/ModRef.h (CaptureComponents)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// What becomes known elsewhere about a pointer. Bits as in the captures attribute.
enum CaptureComponents : uint8
{
	case None = 0;
	case AddressIsNull = 1;
	case Address = 3;
	case ReadProvenance = 4;
	/// Allows access to the memory.
	case Provenance = 12;
	case All = 15;

	public bool Anything => this != .None;
	public bool AnyProvenance => (this & .Provenance) != .None;
	public bool FullProvenance => (this & .Provenance) == .Provenance;

	/// From !captures metadata of a store.
	public static Self FromMetadata(MDNode node)
	{
		if (node == null)
			return .All;
		Self result = .None;
		for (let operand in node.mOperands)
		{
			switch (((MDString)operand).mString)
			{
			case "address": result |= .Address;
			case "address_is_null": result |= .AddressIsNull;
			case "provenance": result |= .Provenance;
			case "read_provenance": result |= .ReadProvenance;
			}
		}
		return result;
	}

	/// Null when everything may be captured.
	public MDNode ToMetadata(Context context)
	{
		if (this == .All)
			return null;
		let names = scope List<Metadata>();
		if ((this & .Address) == .AddressIsNull)
			names.Add(context.GetMDString("address_is_null"));
		else if ((this & .Address) != .None)
			names.Add(context.GetMDString("address"));
		if ((this & .Provenance) == .ReadProvenance)
			names.Add(context.GetMDString("read_provenance"));
		else if (FullProvenance)
			names.Add(context.GetMDString("provenance"));
		return context.GetTuple(params names);
	}
}

/// What a use does with a pointer: what others get to know, and what the result of the user carries on.
struct UseCaptureInfo
{
	public CaptureComponents mUse, mResult;

	public this(CaptureComponents use, CaptureComponents result = .None)
	{
		mUse = use;
		mResult = result;
	}

	/// The result is based on the pointer, and nothing else happens to it.
	public static Self Passthrough => .(.None, .All);
}

/// Hears about the uses that capture something.
abstract class CaptureTracker
{
	public enum Action
	{
		Stop,
		Continue,
		/// The users of the result do not matter.
		ContinueIgnoringReturn
	}

	/// Not all uses were looked at, so anything may be captured.
	public abstract void TooManyUses();
	public virtual bool ShouldExplore(Use* use) => true;
	public abstract Action Captured(Use* use, UseCaptureInfo info);
}

static class CaptureTracking
{
	const int cMaxUses = 100;

	public typealias StopCondition = function bool(CaptureComponents);
	public static bool StopAtAnything(CaptureComponents captured) => captured.Anything;
	public static bool StopAtFullProvenance(CaptureComponents captured) => captured.FullProvenance;

	class SimpleTracker : CaptureTracker
	{
		public bool mReturnCaptures;
		public CaptureComponents mMask;
		public StopCondition mStop;
		public CaptureComponents mCaptured;

		public override void TooManyUses() { mCaptured = mMask; }

		protected virtual bool IsIgnored(Instruction user) => (user.mOpcode == .Ret) && !mReturnCaptures;

		public override Action Captured(Use* use, UseCaptureInfo info)
		{
			if (IsIgnored((Instruction)use.mUser))
				return .ContinueIgnoringReturn;
			let captured = info.mUse & mMask;
			if (!captured.Anything)
				return .Continue;
			mCaptured |= captured;
			return mStop(mCaptured) ? .Stop : .Continue;
		}
	}

	/// Only uses that may run before an instruction count.
	class BeforeTracker : SimpleTracker
	{
		public Instruction mBefore;
		public bool mIncludeBefore;
		public DominatorTree mTree;
		public LoopInfo mLoops;

		protected override bool IsIgnored(Instruction user)
		{
			if (base.IsIgnored(user))
				return true;
			if (user == mBefore)
				return !mIncludeBefore;
			if (!mTree.IsReachable(user.mParent))
				return true;
			return !Reachability.Between(user, mBefore, null, mTree, mLoops);
		}
	}

	class EarliestTracker : CaptureTracker
	{
		public bool mReturnCaptures;
		public CaptureComponents mMask;
		public DominatorTree mTree;
		public IRFunction mFunc;
		public Instruction mEarliest;
		public CaptureComponents mCaptured;

		public override void TooManyUses()
		{
			mCaptured = mMask;
			mEarliest = mFunc.mFirst.mFirst;
		}

		public override Action Captured(Use* use, UseCaptureInfo info)
		{
			let user = (Instruction)use.mUser;
			if ((user.mOpcode == .Ret) && !mReturnCaptures)
				return .ContinueIgnoringReturn;
			let captured = info.mUse & mMask;
			if (captured.Anything)
			{
				mEarliest = (mEarliest == null) ? user : mTree.FindNearestCommonDominator(mEarliest, user);
				mCaptured |= captured;
			}
			return .Continue;
		}
	}

	/// What of a pointer may be captured anywhere in the function, limited to the components of mask.
	public static CaptureComponents MayBeCaptured(Value pointer, bool returnCaptures, CaptureComponents mask = .All, StopCondition stop = null,
		int maxUses = cMaxUses)
	{
		let tracker = scope SimpleTracker() { mReturnCaptures = returnCaptures, mMask = mask, mStop = stop ?? => StopAtAnything };
		Track(pointer, tracker, maxUses);
		return tracker.mCaptured;
	}

	/// The same for what happens before an instruction. Without a tree it is what happens anywhere.
	public static CaptureComponents MayBeCapturedBefore(Value pointer, bool returnCaptures, Instruction before, DominatorTree tree, bool includeBefore,
		CaptureComponents mask = .All, StopCondition stop = null, LoopInfo loops = null, int maxUses = cMaxUses)
	{
		if (tree == null)
			return MayBeCaptured(pointer, returnCaptures, mask, stop, maxUses);
		let tracker = scope BeforeTracker()
		{
			mReturnCaptures = returnCaptures, mMask = mask, mStop = stop ?? => StopAtAnything, mBefore = before, mIncludeBefore = includeBefore, mTree = tree, mLoops = loops
		};
		Track(pointer, tracker, maxUses);
		return tracker.mCaptured;
	}

	/// An instruction that all captures follow, or null when there is none.
	public static Instruction FindEarliest(Value pointer, IRFunction func, bool returnCaptures, DominatorTree tree, CaptureComponents mask,
		out CaptureComponents captured)
	{
		let tracker = scope EarliestTracker() { mReturnCaptures = returnCaptures, mMask = mask, mTree = tree, mFunc = func };
		Track(pointer, tracker, cMaxUses);
		captured = tracker.mCaptured;
		return tracker.mEarliest;
	}

	/// What one use does. The base is the pointer that the search started from.
	public static UseCaptureInfo GetUseKind(Use* use, Value pointer)
	{
		let inst = use.mUser as Instruction;
		// TODO: constant expressions, as upstream.
		if (inst == null)
			return .(.All);
		switch (inst.mOpcode)
		{
		case .Call, .Invoke:
			let call = (CallBase)inst;
			if (ValueTracking.IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(call, true))
				return .Passthrough;
			// The address of a volatile access is visible.
			if ((call.IsMemSet || call.IsMemTransfer) && call.IsVolatileMemIntrinsic)
				return .(.All);
			if (use == &call.mOperands[call.NumOperands - 1])
				return .(.None);
			let info = call.GetCaptureInfo(use.OperandIndex);
			CaptureComponents mask = .All;
			// A call that writes nothing and returns nothing can only throw or not return depending on the address.
			if (((call.MemoryEffects & 0xAAAAAAAAAAAAAAAA) == 0) && call.mType.IsVoid)
				mask = .Address;
			return .((CaptureComponents)(info & 15) & mask, (.)(info >> 4 & 15));
		case .Load: return .(inst.IsVolatile ? .All : .None);
		case .VAArg: return .(.None);
		case .Store:
			if (use.OperandIndex == 0)
				return .(.FromMetadata(inst.GetMetadata((.)MDKind.Captures)));
			return .(inst.IsVolatile ? .All : .None);
		case .AtomicRMW, .AtomicCmpXchg: return .(((use.OperandIndex != 0) || inst.IsVolatile) ? .All : .None);
		case .GetElementPtr:
			// Splatting a pointer is not followed.
			return inst.mType.IsVector ? .(.All) : .Passthrough;
		case .BitCast, .PHI, .Select, .AddrSpaceCast: return .Passthrough;
		case .PtrToAddr: return .(.Address);
		case .ICmp:
			if ((inst.GetOperand(1 - use.OperandIndex) is ConstantPointerNull) && ((CmpInst)inst).mPredicate.IsEquality)
			{
				// Whether an allocation failed says nothing about where it is.
				if ((use.mValue.mType.AddressSpace == 0) && AAResults.IsNoAliasCall(use.mValue.StripPointerCasts()))
					return .(.None);
				if (use.mValue == pointer)
					return .(.AddressIsNull);
			}
			return .(.Address);
		default: return .(.All);
		}
	}

	/// Reports the captures of a pointer and everything based on it.
	public static void Track(Value pointer, CaptureTracker tracker, int maxUses = cMaxUses)
	{
		let worklist = scope List<Use*>();
		let visited = scope HashSet<Use*>();
		bool AddUses(Value value)
		{
			for (let use in value.Uses)
			{
				if (visited.Count >= maxUses)
				{
					tracker.TooManyUses();
					return false;
				}
				if (visited.Add(use) && tracker.ShouldExplore(use))
					worklist.Add(use);
			}
			return true;
		}
		if (!AddUses(pointer))
			return;
		while (!worklist.IsEmpty)
		{
			let use = worklist.PopBack();
			let info = GetUseKind(use, pointer);
			if (info.mUse.Anything)
			{
				switch (tracker.Captured(use, info))
				{
				case .Stop: return;
				case .ContinueIgnoringReturn: continue;
				case .Continue:
					// The result captures nothing that is not captured already.
					if (!(info.mResult & ~info.mUse).Anything)
						continue;
				}
			}
			if (info.mResult.Anything && !AddUses(use.mUser))
				return;
		}
	}
}
