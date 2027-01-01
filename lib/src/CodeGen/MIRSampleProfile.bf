// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRSampleProfile.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.CodeGen;

/// fs-profile-loader: sets the probabilities of branches from a profile that tells copies of code apart which optimizations made.
class MIRProfileLoader
{
	/// -fs-profile-file and -fs-remapping-file
	public static String sFile = new .() ~ delete _;
	public static String sRemapFile = new .() ~ delete _;
	/// -disable-ra-fsprofile-loader and -disable-layout-fsprofile-loader
	public static bool sSkipsAllocation, sSkipsLayout;
	/// -show-fs-branchprob and what counts as worth showing, by the change in percent and the samples of the block
	public static bool sShows;
	public static int sShownPercent = 10, sShownWeight = 10000;
	/// -sample-profile-use-profi and -sample-profile-max-propagate-iterations
	public static bool sUsesProfi;
	public static int sMaxIterations = 100;

	ProfileDiagnostics mDiagnostics = new .() ~ delete _;
	SampleProfileReader mReader ~ delete _;
	PseudoProbeManager mProbes ~ delete _;
	bool mIsValid;
	FunctionSamples mSamples;
	Dictionary<MDNode, FunctionSamples> mByLocation = new .() ~ delete _;

	/// pass is that of the discriminators added last.
	this(Module module, int pass)
	{
		switch (SampleProfileReader.Create(sFile, mDiagnostics, pass, sRemapFile))
		{
		case .Ok(let reader): mReader = reader;
		case .Err(let error):
			Flush();
			CodeGenError.Fatal(scope $"{sFile}: Could not open profile: {error.Message}");
		}
		mReader.mModule = module;
		mIsValid = mReader.Read() == .Success;
		Flush();
		if (mReader.mIsProbeBased)
			mProbes = new .(module);
	}

	void Flush()
	{
		Console.Error.Write(mDiagnostics.mText);
		mDiagnostics.mText.Clear();
	}

	/// Each of the passes reads the profile on its own, as the discriminators in it are cut off differently.
	public static void Run(MachineFunction func, MachinePassManager manager, int pass)
	{
		ref MIRProfileLoader loader = ref manager.mProfileLoaders[pass];
		if (loader == null)
			loader = new .(func.mSource.mModule, pass);
		if (!loader.mIsValid)
			return;
		func.RenumberBlocks();
		if (loader.Run(func, manager))
			DeleteAndNullify!(manager.mFrequencies);
	}

	bool Run(MachineFunction func, MachinePassManager manager)
	{
		if (!mReader.mIsFS)
			return false;
		mByLocation.Clear();
		let source = func.mSource;
		mSamples = mReader.GetSamplesFor(source);
		if ((mSamples == null) || mSamples.IsEmpty)
			return false;
		if (mProbes != null)
		{
			if (!mProbes.IsValid(source, mSamples))
				return false;
		}
		else
		{
			let subprogram = source.Subprogram;
			if (subprogram == null)
				Console.Error.WriteLine($"warning: No debug information found in function {source.Name}: Function profile not used");
			if ((subprogram == null) || (subprogram.GetUInt("line") == 0))
				return false;
		}
		let weights = scope SampleWeights<MachineBasicBlock, MachineLoop>();
		bool hasSamples = false;
		for (let block in func.Blocks)
		{
			uint64 max = 0;
			bool isSampled = false;
			for (let inst in block.Instructions)
			{
				let weight = GetWeight(inst);
				isSampled |= weight != null;
				max = Math.Max(max, weight.GetValueOrDefault());
			}
			hasSamples |= isSampled;
			weights.AddBlock(block, isSampled ? (uint64?)max : null);
		}
		if (!hasSamples)
			return false;
		InlineProfile.SetEntryCount(source, mSamples.mHeadSamples + 1, scope .());
		if (sUsesProfi)
		{
			weights.Infer(null);
			if (weights[func.FirstBlock] > 0)
				InlineProfile.SetEntryCount(source, weights[func.FirstBlock], scope .());
		}
		else
			weights.Propagate(manager.Dominators, manager.PostDominators, manager.Loops, mSamples.mHeadSamples, sMaxIterations);
		for (let block in func.Blocks)
			SetProbabilities(block, weights);
		return true;
	}

	uint64? GetWeight(MachineInstr inst)
	{
		let location = inst.mDebugLoc;
		LineLocation place;
		if (mProbes != null)
		{
			if (!inst.IsPseudoProbe)
				return null;
			place = .((.)inst.mOperands[1].Imm, location?.Discriminator ?? 0);
		}
		else
		{
			if ((location == null) || (MIRFSDiscriminator.sIsImproved && inst.IsMetaInstruction))
				return null;
			place = .(FunctionSamples.GetOffset(location), location.Discriminator);
		}
		var samples = mSamples;
		if (location != null)
		{
			if (mByLocation.TryAdd(location, ?, let entry))
				*entry = mSamples.FindFunctionSamples(location, mReader.mRemapper);
			samples = *entry;
		}
		return samples?.FindBody(place)?.mSamples;
	}

	static void SetProbabilities(MachineBasicBlock block, SampleWeights<MachineBasicBlock, MachineLoop> weights)
	{
		if (block.mSuccessors.Count < 2)
			return;
		uint64 sum = 0;
		for (let successor in block.mSuccessors)
			sum += weights.GetEdge(block, successor);
		if (sum == 0)
			return;
		let factor = (sum > uint32.MaxValue) ? sum / uint32.MaxValue + 1 : 1;
		for (let successor in block.mSuccessors)
		{
			let index = @successor.Index;
			let old = block.GetSuccessorProbability(index);
			let probability = BranchProbability.Get(weights.GetEdge(block, successor) / factor, sum / factor);
			if (old == probability)
				continue;
			block.SetSuccessorProbability(index, probability);
			if (sShows)
				Show(block, successor, sum, old, probability);
		}
	}

	static void Show(MachineBasicBlock block, MachineBasicBlock successor, uint64 weight, BranchProbability old, BranchProbability probability)
	{
		let difference = (old > probability) ? old - probability : probability - old;
		if ((difference < .Get((.)sShownPercent, 100)) || (weight < (uint64)sShownWeight))
			return;
		let text = scope String();
		void AddPlace(MDNode location, StringView prefix)
		{
			if (location != null)
			{
				let file = location.ScopeNode?.File?.GetString("filename") ?? "";
				let line = location.GetUInt("line"), column = location.GetUInt("column");
				text.AppendF($"{prefix}{file}:{line}:{column}");
			}
		}
		void Add(BranchProbability value)
		{
			let percent = Math.Round(value.ToDouble() * 100 * 100) / 100;
			text.AppendF($"0x{value.Numerator:x8} / 0x{BranchProbability.One.Numerator:x8} = {percent:F2}%");
		}
		text.AppendF($"Set branch fs prob: MBB ({block.mNumber} -> {successor.mNumber}): ");
		AddPlace(block.FindBranchDebugLoc(), "");
		AddPlace(successor.FindBranchDebugLoc(), "-->");
		text.AppendF($" W={weight}  ");
		Add(old);
		text.Append(" --> ");
		Add(probability);
		Console.Error.WriteLine(text);
	}
}
