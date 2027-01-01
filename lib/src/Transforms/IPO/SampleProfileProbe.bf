// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/SampleProfileProbe.cpp and llvm/include/llvm/Analysis/EHUtils.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.IPO;

/// Numbers the blocks and calls of a function, and computes a hash that tells whether a profile is for the same code.
class SampleProfileProber
{
	IRFunction mFunc;
	/// Blocks of exception handling and unreachable ones, whose calls have no probes either
	HashSet<BasicBlock> mCold = new .() ~ delete _;
	/// Together with those behind invokes, which are as good as part of the block before
	HashSet<BasicBlock> mIgnored = new .() ~ delete _;
	Dictionary<BasicBlock, uint32> mBlockIndices = new .() ~ delete _;
	List<(BasicBlock block, uint32 index)> mBlocks = new .() ~ delete _;
	List<(CallBase call, uint32 index)> mCalls = new .() ~ delete _;
	uint64 mHash;

	public this(IRFunction func)
	{
		mFunc = func;
		FindEHOnlyBlocks(func, mCold);
		for (let block in func.Blocks)
		{
			if ((block != func.mFirst) && !HasPredecessors(block))
				mCold.Add(block);
		}
		for (let block in mCold)
			mIgnored.Add(block);
		FindInvokeDestinations();
		AssignIndices();
		ComputeHash();
	}

	static bool HasPredecessors(BasicBlock block)
	{
		for (let use in block.Uses)
		{
			if ((use.mUser as Instruction)?.IsTerminator ?? false)
				return true;
		}
		return false;
	}

	/// Blocks that only exceptions lead to. (computeEHOnlyBlocks)
	static void FindEHOnlyBlocks(IRFunction func, HashSet<BasicBlock> result)
	{
		// Reached in other ways wins over reached by exceptions. Nothing is known of the others.
		let normal = scope HashSet<BasicBlock>();
		Mark(func.mFirst, normal);
		let exceptional = scope HashSet<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (block.FirstNonPhi.IsEHPad)
				Mark(block, exceptional);
		}
		for (let block in exceptional)
		{
			if (!normal.Contains(block))
				result.Add(block);
		}
	}

	static void Mark(BasicBlock start, HashSet<BasicBlock> marked)
	{
		let work = scope List<BasicBlock>() { start };
		marked.Add(start);
		let successors = scope List<BasicBlock>();
		while (!work.IsEmpty)
		{
			successors.Clear();
			work.PopBack().GetSuccessors(successors);
			for (let next in successors)
			{
				if (!next.FirstNonPhi.IsEHPad && marked.Add(next))
					work.Add(next);
			}
		}
	}

	void FindInvokeDestinations()
	{
		let predecessors = scope List<BasicBlock>();
		for (let block in mFunc.Blocks)
		{
			if (block.Terminator.mOpcode != .Invoke)
				continue;
			var next = block.Terminator.GetSuccessor(0);
			mIgnored.Add(next);
			// The destination may have been split.
			while (true)
			{
				predecessors.Clear();
				next.GetPredecessors(predecessors);
				if ((predecessors.Count != 1) || (predecessors[0].Terminator.NumSuccessors != 1) || !mIgnored.Add(predecessors[0]))
					break;
				next = predecessors[0];
			}
		}
	}

	void AssignIndices()
	{
		uint32 last = 0;
		for (let block in mFunc.Blocks)
		{
			if (!mIgnored.Contains(block))
			{
				mBlocks.Add((block, ++last));
				mBlockIndices[block] = last;
			}
			if (mCold.Contains(block))
				continue;
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((call == null) || !call.IntrinsicName.IsEmpty)
					continue;
				if (last >= 0xFFFF)
				{
					Console.Error.WriteLine($"warning: {mFunc.mModule.mIdentifier}: Pseudo instrumentation incomplete for {mFunc.Name} because it's too large");
					return;
				}
				mCalls.Add((call, ++last));
			}
		}
	}

	/// The terminator that the block had before the front end or a pass put calls that may throw into it.
	Instruction GetOriginalTerminator(BasicBlock head)
	{
		var head;
		while (true)
		{
			let terminator = head.Terminator;
			if ((terminator.mOpcode != .Invoke) && ((terminator.NumSuccessors != 1) || !mIgnored.Contains(terminator.GetSuccessor(0))))
				return terminator;
			head = terminator.GetSuccessor(0);
		}
	}

	void ComputeHash()
	{
		var crc = JamCRC();
		int numBytes = 0;
		for (let entry in mBlocks)
		{
			let terminator = GetOriginalTerminator(entry.block);
			for (int i < terminator.NumSuccessors)
			{
				if (!mBlockIndices.TryGetValue(terminator.GetSuccessor(i), var index))
					continue;
				crc.Update(.((uint8*)&index, 4));
				numBytes += 4;
			}
		}
		mHash = (((uint64)mCalls.Count << 48) | ((uint64)numBytes << 32) | crc.mCRC) & 0x0FFFFFFFFFFFFFFF;
	}

	/// Calls without a location get one without a line, so that they can hold a discriminator.
	void AssignLocation(Instruction inst)
	{
		let subprogram = mFunc.Subprogram;
		if ((inst.DebugLoc == null) && (subprogram != null))
			inst.DebugLoc = DebugInfo.GetLocation(mFunc.mModule.mContext, 0, 0, subprogram, null);
	}

	static bool HasLine(Instruction inst) => (!(inst is PHINode)) && !((inst is CallBase) && ((CallBase)inst).IsLifetimeMarker) && (inst.DebugLoc != null);

	public void Instrument(NamedMDNode descriptors)
	{
		let module = mFunc.mModule;
		let context = module.mContext;
		var name = mFunc.Name;
		if (let subprogram = mFunc.Subprogram)
		{
			name = subprogram.GetString("linkageName");
			if (name.IsEmpty)
				name = subprogram.GetString("name");
		}
		let guid = MCPseudoProbe.GetGUID(name.StartsWith('\x01') ? name.Substring(1) : name);
		let wide = context.GetInt(64);
		for (let (block, index) in mBlocks)
		{
			// The probe needs the location of an instruction that is there for the code of the block.
			var inst = block.FirstInsertionPoint;
			while ((inst != block.Terminator) && !HasLine(inst))
				inst = inst.mNext;
			let builder = scope IRBuilder(inst);
			let probe = builder.Call(Intrinsic.Get("llvm.pseudoprobe").Declare(module), Value[?](context.GetInt(wide, guid), context.GetInt(wide, index),
				context.GetInt(context.GetInt(32), 0), context.GetInt(wide, PseudoProbe.cFullFactor)));
			probe.DebugLoc = inst.DebugLoc;
			AssignLocation(probe);
			if ((probe.DebugLoc != null) && (probe.DebugLoc.Discriminator != 0))
				probe.DebugLoc = Discriminators.CloneWithDiscriminator(probe.DebugLoc, 0);
		}
		for (let (call, index) in mCalls)
		{
			AssignLocation(call);
			if (call.DebugLoc != null)
			{
				call.DebugLoc = Discriminators.CloneWithDiscriminator(call.DebugLoc, PseudoProbe.Pack(index,
					(call.CalledFunction != null) ? .DirectCall : .IndirectCall, 0, PseudoProbe.cFullCallFactor,
					Discriminators.GetBase(call.DebugLoc.Discriminator)));
			}
		}
		descriptors.mOperands.Add(context.GetTuple(context.GetValueMetadata(context.GetInt(wide, guid)), context.GetValueMetadata(context.GetInt(wide, mHash)),
			context.GetMDString(name)));
	}
}

/// pseudo-probe: marks blocks and calls for sample profiles that do not depend on debug info.
class SampleProfileProbePass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let descriptors = module.GetOrAddNamedMetadata(PseudoProbe.cDescriptors);
		let funcs = scope List<IRFunction>();
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration)
				funcs.Add(func);
		}
		for (let func in funcs)
			scope SampleProfileProber(func).Instrument(descriptors);
		return .None();
	}
}

/// pseudo-probe-update: passes may have copied probes. Divides the samples among the copies by how often they run.
class PseudoProbeUpdatePass : ModulePass
{
	struct Key : this(uint32 mIndex, uint64 mHash), IHashable
	{
		public int GetHashCode() => (int)(mHash &* 31 &+ mIndex);
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		if (analyses.GetOption("update-pseudo-probe", 1) == 0)
			return .None();
		for (let func in module.mFunctions)
		{
			if (!func.IsDeclaration)
				Update(func, analyses.Get<BlockFrequencyInfo>(func));
		}
		return .None();
	}

	void Update(IRFunction func, BlockFrequencyInfo frequencies)
	{
		let sums = scope Dictionary<Key, float>();
		for (int step < 2)
		{
			for (let block in func.Blocks)
			{
				let count = frequencies.GetProfileCount(block).GetValueOrDefault();
				for (let inst in block.Instructions)
				{
					let probe = PseudoProbe.Get(inst);
					if (probe == null)
						continue;
					let key = Key(probe.Value.mIndex, PseudoProbe.GetCallStackHash(inst.DebugLoc));
					sums.TryAdd(key, ?, let sum);
					if (step == 0)
						*sum += (float)count;
					else if (*sum != 0)
						PseudoProbe.SetFactor(inst, (float)count / *sum);
				}
			}
		}
	}
}
