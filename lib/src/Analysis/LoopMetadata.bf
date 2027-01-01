// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the functions for loop metadata and loop probabilities in llvm/lib/Transforms/Utils/LoopUtils.cpp, of
// Loop::setLoopAlreadyUnrolled in llvm/lib/Analysis/LoopInfo.cpp and of getBranchProbability in the former
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Analysis;

/// What the source says about a transformation of a loop.
enum TransformationMode
{
	Unspecified,
	/// All transformations that are not asked for are off.
	Disabled,
	ForcedByUser,
	SuppressedByUser
}

extension Loop
{
	const String cEstimatedTripCount = "llvm.loop.estimated_trip_count";

	/// A node that refers to itself first, followed by the options.
	public static MDNode CreateLoopID(Context context, List<Metadata> options)
	{
		let node = context.CreateNode();
		node.mDistinct = true;
		node.mOperands.Add(node);
		node.mOperands.AddRange(options);
		return node;
	}

	/// The options on the loop that the filter keeps.
	public void GetOptions(List<Metadata> result, delegate bool(MDNode option) filter)
	{
		let id = LoopID;
		if (id == null)
			return;
		for (int i = 1; i < id.mOperands.Count; i++)
		{
			let option = id.mOperands[i] as MDNode;
			if ((option == null) || filter(option))
				result.Add(id.mOperands[i]);
		}
	}

	public static StringView GetOptionName(MDNode option) => (option.mOperands.IsEmpty ? null : option.mOperands[0] as MDString)?.mString ?? "";

	/// (addStringMetadataToLoop)
	public void SetIntOption(StringView name, uint32 value)
	{
		if (GetIntOption(name) == (int)value)
			return;
		let context = Header.Context;
		let options = scope List<Metadata>();
		GetOptions(options, scope (option) => (option.mOperands.Count != 2) || (GetOptionName(option) != name));
		options.Add(context.GetTuple(context.GetMDString(name), context.GetValueMetadata(context.GetInt32(value))));
		SetLoopID(CreateLoopID(context, options));
	}

	/// Replaces the options about unrolling by one that turns it off.
	public void SetAlreadyUnrolled()
	{
		ReplaceOptions("llvm.loop.unroll.", "llvm.loop.unroll.disable");
	}

	/// Replaces all options whose names start with prefix by one without a value. (makePostTransformationMetadata)
	public void ReplaceOptions(StringView prefix, StringView name)
	{
		let context = Header.Context;
		let options = scope List<Metadata>();
		GetOptions(options, scope (option) => !GetOptionName(option).StartsWith(prefix));
		options.Add(context.GetTuple(context.GetMDString(name)));
		SetLoopID(CreateLoopID(context, options));
	}

	/// Gives the loop the options that the old node had for the result of a transformation: those listed in it under one
	/// of the names. Returns false if there are none. (makeFollowupLoopID)
	public bool SetFollowup(MDNode old, params Span<StringView> names)
	{
		if (old == null)
			return false;
		bool found = false;
		let options = scope List<Metadata>();
		for (let name in names)
		{
			for (int i = 1; i < old.mOperands.Count; i++)
			{
				let option = old.mOperands[i] as MDNode;
				if ((option == null) || (GetOptionName(option) != name))
					continue;
				found = true;
				for (int j = 1; j < option.mOperands.Count; j++)
					options.Add(option.mOperands[j]);
				break;
			}
		}
		if (!found)
			return false;
		// Every option of the old node is dropped, among them the one found.
		SetLoopID(options.IsEmpty ? null : CreateLoopID(old.mContext, options));
		return true;
	}

	/// Gives the loop those options of the old node that do not start with prefix, and those that it had for the result of a transformation. (makeFollowupLoopID with
	/// AlwaysNew)
	public void SetFollowupExcept(MDNode old, StringView prefix, params Span<StringView> names)
	{
		if (old == null)
		{
			SetLoopID(null);
			return;
		}
		let options = scope List<Metadata>();
		for (int i = 1; i < old.mOperands.Count; i++)
		{
			let option = old.mOperands[i] as MDNode;
			if ((option == null) || !GetOptionName(option).StartsWith(prefix))
				options.Add(old.mOperands[i]);
		}
		for (let name in names)
		{
			for (int i = 1; i < old.mOperands.Count; i++)
			{
				let option = old.mOperands[i] as MDNode;
				if ((option == null) || (GetOptionName(option) != name))
					continue;
				for (int j = 1; j < option.mOperands.Count; j++)
					options.Add(option.mOperands[j]);
				break;
			}
		}
		SetLoopID(options.IsEmpty ? null : CreateLoopID(old.mContext, options));
	}

	public bool DisablesUnforcedTransforms => HasTrueOption("llvm.loop.disable_nonforced");

	TransformationMode GetTransformationMode(StringView prefix, bool hasFull)
	{
		if (HasTrueOption(scope $"{prefix}.disable"))
			return .SuppressedByUser;
		if (let count = GetIntOption(scope $"{prefix}.count"))
			return (count == 1) ? .SuppressedByUser : .ForcedByUser;
		if (HasTrueOption(scope $"{prefix}.enable") || (hasFull && HasTrueOption(scope $"{prefix}.full")))
			return .ForcedByUser;
		return DisablesUnforcedTransforms ? .Disabled : .Unspecified;
	}

	public TransformationMode UnrollMode => GetTransformationMode("llvm.loop.unroll", true);
	public TransformationMode UnrollAndJamMode => GetTransformationMode("llvm.loop.unroll_and_jam", false);

	// Probabilities

	/// The conditional branch at the end of the only latch that leaves the loop, or null.
	Instruction ExitingLatchBranch
	{
		get
		{
			let latch = Latch;
			if (latch == null)
				return null;
			let branch = latch.Terminator;
			return ((branch.mOpcode == .Br) && (branch.NumSuccessors == 2) && IsExiting(latch)) ? branch : null;
		}
	}

	/// How often the body of the loop probably runs, or null. Metadata goes before branch weights.
	public uint32? EstimatedTripCount
	{
		get
		{
			let branch = ExitingLatchBranch;
			if (branch == null)
				return null;
			if (let count = GetIntOption(cEstimatedTripCount))
				return (count == 0) ? null : (uint32)count;
			if (!ProfData.Extract(branch, var back, var exit))
				return null;
			if (Contains(branch.GetSuccessor(1)))
				Swap!(back, exit);
			if (exit == 0)
				return null;
			let taken = back / exit + ((back % exit > (exit - 1) / 2) ? 1 : 0);
			return (taken >= uint32.MaxValue) ? uint32.MaxValue : (uint32)taken + 1;
		}
	}

	public void SetEstimatedTripCount(uint32 count)
	{
		if (ExitingLatchBranch != null)
			SetIntOption(cEstimatedTripCount, count);
	}

	/// How often the loop is probably left, in terms of the branch weights of the latch, or null.
	public uint32? EstimatedInvocationWeight
	{
		get
		{
			let branch = ExitingLatchBranch;
			if (branch == null)
				return null;
			if (!ProfData.Extract(branch, var back, var exit))
				return null;
			if (Contains(branch.GetSuccessor(1)))
				Swap!(back, exit);
			return (exit == 0) ? null : (uint32?)(uint32)exit;
		}
	}

	/// Sets the branch weights of the latch as well.
	public void SetEstimatedTripCount(uint32 count, uint32 invocationWeight)
	{
		let branch = ExitingLatchBranch;
		if (branch == null)
			return;
		SetIntOption(cEstimatedTripCount, count);
		uint32 exit = 1, back = 0;
		if (count != 0)
		{
			exit = invocationWeight;
			back = (count - 1) &* exit;
		}
		if (branch.GetSuccessor(0) != Header)
			Swap!(back, exit);
		branch.SetMetadata((.)MDKind.Prof, ProfData.CreateBranchWeights(Header.Context, scope uint64[](back, exit)));
	}

	/// The probability that the latch goes on with another iteration.
	public BranchProbability BackedgeProbability
	{
		get
		{
			let branch = ExitingLatchBranch;
			return (branch != null) ? GetProbability(branch, (branch.GetSuccessor(0) == Header) ? 0 : 1) : .Unknown;
		}
		set
		{
			if (let branch = ExitingLatchBranch)
				SetProbability(branch, value, (branch.GetSuccessor(0) == Header) ? 0 : 1);
		}
	}

	static BranchProbability GetProbability(Instruction branch, int successor)
	{
		if (!ProfData.Extract(branch, let ifTrue, let ifFalse) || (ifTrue + ifFalse == 0))
			return .Unknown;
		return .Get((successor == 0) ? ifTrue : ifFalse, ifTrue + ifFalse);
	}

	/// Sets the weights of a conditional branch so that the successor is reached with the probability.
	public static void SetProbability(Instruction branch, BranchProbability probability, int successor)
	{
		uint64[2] weights = .(probability.Numerator, probability.Complement.Numerator);
		if (successor != 0)
			Swap!(weights[0], weights[1]);
		ProfData.Set(branch, weights);
	}
}
