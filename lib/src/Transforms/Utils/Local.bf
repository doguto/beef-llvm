// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/Local.cpp: dead code, terminators and alignment. The other Local*.bf files hold the rest.
// Passes that change edges drop the dominator tree, so nothing here updates one.
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.TargetParser;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.Transforms.Utils;

static class Local
{
	// Dead code

	/// Without users, and removing it changes nothing.
	public static bool IsTriviallyDead(Instruction inst, TargetLibraryInfo library = null) =>
		!inst.HasUses && WouldBeTriviallyDead(inst, library);

	/// Nothing but the users would notice if the instruction moved to where only some of them see it.
	public static bool WouldBeTriviallyDeadOnUnusedPaths(Instruction inst, TargetLibraryInfo library = null)
	{
		// These have a meaning for the code around them.
		if ((inst.IntrinsicID == .Stacksave) || (inst.IntrinsicID == .LaunderInvariantGroup) || inst.IsLifetimeStartOrEnd)
			return false;
		return WouldBeTriviallyDead(inst, library);
	}

	/// Whether the instruction could go if it had no users.
	public static bool WouldBeTriviallyDead(Instruction inst, TargetLibraryInfo library = null)
	{
		if (inst.IsTerminator || inst.IsEHPad)
			return false;
		let call = inst as CallBase;
		if ((call != null) && MemoryBuiltins.IsRemovableAlloc(call, library))
			return true;
		let intrinsic = inst.IntrinsicID;
		if (!inst.WillReturn)
		{
			switch (intrinsic)
			{
			case .ExperimentalGuard:
				let condition = inst.GetOperand(0) as ConstantInt;
				return (condition != null) && condition.mValue.IsOne;
			// These trap in a defined way, but upstream accepts losing that.
			case .WasmTruncSigned, .WasmTruncUnsigned, .PtrauthAuth, .PtrauthResign: return true;
			default: return false;
			}
		}
		if (!inst.MayHaveSideEffects)
			return true;
		switch (intrinsic)
		{
		case .Stacksave, .LaunderInvariantGroup, .AllowRuntimeCheck, .AllowUbsanCheck: return true;
		case .LifetimeStart, .LifetimeEnd:
			// Pointless when nothing else uses the object.
			let object = inst.GetOperand(0);
			if (object is PoisonValue)
				return true;
			for (let user in object.Users)
			{
				if (!IsLifetimeIntrinsic(user))
					return false;
			}
			return true;
		case .Assume:
			if (AssumeBundles.IsAssumeWithEmptyBundle(call))
			{
				let condition = inst.GetOperand(0) as ConstantInt;
				return (condition != null) && !condition.mValue.IsZero;
			}
		default:
			if (IsConstrainedFPIntrinsic(inst))
				return call.ExceptionBehavior.Value != .Strict;
		}
		if (call != null)
		{
			if (let freed = MemoryBuiltins.GetFreedOperand(call, library))
			{
				if (let constant = freed as Constant)
					return constant.IsNullValue || (constant is UndefValue);
			}
			if (ConstantFolding.IsMathLibCallNoop(call, library))
				return true;
		}
		// Loads of constants, atomic ones included.
		if ((inst.mOpcode == .Load) && !inst.IsVolatile)
		{
			let global = inst.GetOperand(0).StripPointerCasts() as GlobalVariable;
			return (global != null) && global.mIsConstant;
		}
		return false;
	}

	/// Erases a value if it is a dead instruction, together with the operands that become dead by that.
	public static bool RecursivelyDeleteTriviallyDeadInstructions(Value value, TargetLibraryInfo library = null,
		delegate void(Instruction) aboutToDelete = null)
	{
		let inst = value as Instruction;
		if ((inst == null) || !IsTriviallyDead(inst, library))
			return false;
		RecursivelyDeleteTriviallyDeadInstructions(scope List<Instruction>()..Add(inst), library, aboutToDelete);
		return true;
	}

	/// All instructions in the list must be trivially dead and differ from each other. The list is empty afterwards.
	public static void RecursivelyDeleteTriviallyDeadInstructions(List<Instruction> dead, TargetLibraryInfo library = null,
		delegate void(Instruction) aboutToDelete = null)
	{
		while (!dead.IsEmpty)
		{
			let inst = dead.PopBack();
			SalvageDebugInfo(inst);
			aboutToDelete?.Invoke(inst);
			DropOperands(inst, library, dead);
			inst.EraseFromParent();
		}
	}

	/// Clears the operands and appends those to dead that lose their last user and serve no other purpose.
	public static void DropOperands(Instruction inst, TargetLibraryInfo library, List<Instruction> dead)
	{
		for (int i < inst.NumOperands)
		{
			let operand = inst.GetOperand(i);
			inst.SetOperand(i, null);
			if ((operand == null) || operand.HasUses || (operand == inst))
				continue;
			if (let source = operand as Instruction)
			{
				if (IsTriviallyDead(source, library))
					dead.Add(source);
			}
		}
	}

	/// Deletes a phi node whose value only goes in a circle or ends in a dead instruction.
	public static bool RecursivelyDeleteDeadPHINode(PHINode phi, TargetLibraryInfo library = null, delegate void(Instruction) aboutToDelete = null)
	{
		let visited = scope HashSet<Instruction>();
		Instruction inst = phi;
		while (!inst.MayHaveSideEffects)
		{
			if (!inst.HasUses)
				return RecursivelyDeleteTriviallyDeadInstructions(inst, library, aboutToDelete);
			if (!inst.HasOneUser)
				return false;
			if (!visited.Add(inst))
			{
				inst.ReplaceAllUsesWith(PoisonValue.Get(inst.mType));
				RecursivelyDeleteTriviallyDeadInstructions(inst, library, aboutToDelete);
				return true;
			}
			inst = (Instruction)inst.mUseList.mUser;
		}
		return false;
	}

	static bool SimplifyAndDelete(Instruction inst, SetVector<Instruction> worklist, DataLayout layout, TargetLibraryInfo library)
	{
		if (IsTriviallyDead(inst, library))
		{
			SalvageDebugInfo(inst);
			let dead = scope List<Instruction>();
			DropOperands(inst, library, dead);
			for (let source in dead)
				worklist.Add(source);
			inst.EraseFromParent();
			return true;
		}
		let simple = InstructionSimplify.Simplify(inst, SimplifyQuery(layout));
		if (simple == null)
			return false;
		for (let user in inst.Users)
		{
			if (user != inst)
				worklist.Add((Instruction)user);
		}
		bool changed = false;
		if (inst.HasUses)
		{
			inst.ReplaceAllUsesWith(simple);
			changed = true;
		}
		if (IsTriviallyDead(inst, library))
		{
			inst.EraseFromParent();
			changed = true;
		}
		return changed;
	}

	/// Simplifies the instructions of a block and deletes dead ones, also in other blocks.
	public static bool SimplifyInstructionsInBlock(BasicBlock block, TargetLibraryInfo library = null)
	{
		let layout = block.DataLayout;
		let worklist = scope SetVector<Instruction>();
		bool changed = false;
		Instruction next;
		for (var inst = block.mFirst; inst.mNext != null; inst = next)
		{
			next = inst.mNext;
			if (!worklist.Contains(inst))
				changed |= SimplifyAndDelete(inst, worklist, layout, library);
		}
		while (!worklist.IsEmpty)
			changed |= SimplifyAndDelete(worklist.PopBack(), worklist, layout, library);
		return changed;
	}

	// Terminators

	/// Turns a terminator with a constant condition, or one that always leads to the same block, into a plain branch.
	public static bool ConstantFoldTerminator(BasicBlock block, bool deleteDeadConditions = false, TargetLibraryInfo library = null)
	{
		let end = block.Terminator;
		switch (end.mOpcode)
		{
		case .Br: return end.IsConditional && FoldBranch(end, deleteDeadConditions, library);
		case .Switch: return FoldSwitch(end, deleteDeadConditions, library);
		case .IndirectBr: return FoldIndirectBranch(end, deleteDeadConditions, library);
		default: return false;
		}
	}

	static bool FoldBranch(Instruction branch, bool deleteDeadConditions, TargetLibraryInfo library)
	{
		let block = branch.mParent;
		let condition = branch.GetOperand(0);
		let ifTrue = branch.GetSuccessor(0), ifFalse = branch.GetSuccessor(1);
		let constant = condition as ConstantInt;
		if ((ifTrue != ifFalse) && (constant == null))
			return false;
		let taken = ((ifTrue == ifFalse) || constant.mValue.IsOne) ? ifTrue : ifFalse;
		((taken == ifTrue) ? ifFalse : ifTrue).RemovePredecessor(block, true);
		let jump = (scope FoldingBuilder(branch)).Br(taken);
		jump.CopyMetadata(branch, .Loop, .Dbg, .Annotation);
		branch.EraseFromParent();
		if ((ifTrue == ifFalse) && deleteDeadConditions)
			RecursivelyDeleteTriviallyDeadInstructions(condition, library);
		return true;
	}

	static bool FoldSwitch(Instruction inst, bool deleteDeadConditions, TargetLibraryInfo library)
	{
		let block = inst.mParent;
		var constant = inst.GetOperand(0) as ConstantInt;
		let other = inst.SwitchDefault;
		var only = other;
		// An unreachable default does not count.
		if ((other.FirstNonPhi.mOpcode == .Unreachable) && (inst.NumCases > 0))
			only = inst.GetCaseBlock(0);
		bool changed = false;
		for (int i = 0; i < inst.NumCases; )
		{
			if (inst.GetCaseValue(i) == constant)
			{
				only = inst.GetCaseBlock(i);
				break;
			}
			if (inst.GetCaseBlock(i) == other)
			{
				// The case adds nothing to the default.
				let node = ProfData.GetValidBranchWeightNode(inst);
				if ((inst.NumCases > 1) && (node != null))
				{
					let weights = scope List<uint64>();
					ProfData.Extract(node, weights);
					weights[0] += weights[i + 1];
					weights[i + 1] = weights.Back;
					weights.PopBack();
					ProfData.Set(inst, weights, ProfData.HasOrigin(node));
				}
				other.RemovePredecessor(block, true);
				inst.RemoveCase(i);
				changed = true;
				// The condition may have been a phi node that is constant now.
				if ((constant == null) && (inst.GetOperand(0) is ConstantInt))
				{
					constant = (.)inst.GetOperand(0);
					i = 0;
				}
				continue;
			}
			if (inst.GetCaseBlock(i) != only)
				only = null;
			i++;
		}
		if ((constant != null) && (only == null))
			only = other;
		let builder = scope FoldingBuilder(inst);
		if (only != null)
		{
			let successors = block.GetSuccessors(.. scope .());
			builder.Br(only);
			var keep = only;
			for (let successor in successors)
			{
				if (successor == keep)
					keep = null;
				else
					successor.RemovePredecessor(block, true);
			}
			let condition = inst.GetOperand(0);
			inst.EraseFromParent();
			if (deleteDeadConditions)
				RecursivelyDeleteTriviallyDeadInstructions(condition, library);
			return true;
		}
		if (inst.NumCases != 1)
			return changed;
		let condition = builder.Compare(.IEQ, inst.GetOperand(0), inst.GetCaseValue(0), "cond");
		let branch = builder.CondBr(condition, inst.GetCaseBlock(0), other);
		let weights = scope List<uint64>();
		if (ProfData.Extract(inst, weights) && (weights.Count == 2))
			branch.SetMetadata((.)MDKind.Prof, ProfData.CreateBranchWeights(block.Context, scope uint64[](weights[1], weights[0])));
		if (let implicitCheck = inst.GetMetadata((.)MDKind.MakeImplicit))
			branch.SetMetadata((.)MDKind.MakeImplicit, implicitCheck);
		inst.EraseFromParent();
		return true;
	}

	static bool FoldIndirectBranch(Instruction inst, bool deleteDeadConditions, TargetLibraryInfo library)
	{
		let block = inst.mParent;
		let address = inst.GetOperand(0).StripPointerCasts() as BlockAddress;
		if (address == null)
			return false;
		let target = (BasicBlock)((User)address).GetOperand(1);
		let successors = block.GetSuccessors(.. scope .());
		let builder = scope FoldingBuilder(inst);
		let jump = builder.Br(target);
		var keep = target;
		for (let successor in successors)
		{
			if (successor == keep)
				keep = null;
			else
				successor.RemovePredecessor(block, true);
		}
		let operand = inst.GetOperand(0);
		inst.EraseFromParent();
		if (deleteDeadConditions)
			RecursivelyDeleteTriviallyDeadInstructions(operand, library);
		// The address no longer keeps its block from being removed.
		if (!address.HasUses)
		{
			block.Context.ForgetConstant(address);
			address.DropAllReferences();
		}
		// Jumping to a block that is not listed is undefined.
		if (keep != null)
		{
			jump.EraseFromParent();
			builder.SetInsertPoint(block);
			builder.mLocation = null;
			builder.Unreachable();
		}
		return true;
	}

	// Alignment

	/// Raises the alignment of an object that belongs to this module. The result is what is known afterwards.
	static uint64 TryEnforceAlignment(Value pointer, uint64 preferred, DataLayout layout)
	{
		let object = pointer.StripPointerCasts();
		if (let alloca = object as AllocaInst)
		{
			// More than the stack has would need realignment at run time.
			if ((preferred > alloca.mAlign) && ((layout.mStackAlign == 0) || (preferred <= layout.mStackAlign)))
				alloca.mAlign = preferred;
			return alloca.mAlign;
		}
		if (let global = object as GlobalVariable)
		{
			let current = global.GetPointerAlignment(layout);
			if ((preferred <= current) || !CanIncreaseAlignment(global))
				return current;
			global.mAlign = preferred;
			if (global.mThreadLocal != .None)
			{
				if (let limit = global.mModule.GetModuleFlag("MaxTLSAlign") as ConstantInt)
				{
					if (limit.ZExtValue >= 8)
						global.mAlign = Math.Min(preferred, limit.ZExtValue / 8);
				}
			}
			return global.mAlign;
		}
		return 1;
	}

	static bool CanIncreaseAlignment(GlobalVariable global)
	{
		if (!global.IsStrongDefinitionForLinker || ((global.mSection != null) && (global.mAlign != 0)))
			return false;
		// ELF executables may hold a copy of a variable of a shared library, made with the old alignment.
		let triple = Triple(global.mModule.mTargetTriple);
		return !triple.IsOSBinFormatELF || global.mDSOLocal || global.mLinkage.IsLocal || (global.mVisibility != .Default);
	}

	/// What is known of a pointer's alignment, after trying to raise it to preferred unless that is 0.
	public static uint64 GetOrEnforceKnownAlignment(Value pointer, uint64 preferred, DataLayout layout, Instruction context = null,
		AssumptionCache assumptions = null, DominatorTree tree = null)
	{
		let known = ValueTracking.ComputeKnownBits(pointer, layout, assumptions, context, tree);
		let zeros = Math.Min(known.CountMinTrailingZeros, 32);
		let align = 1UL << Math.Min(known.BitWidth - 1, zeros);
		return (preferred > align) ? Math.Max(align, TryEnforceAlignment(pointer, preferred, layout)) : align;
	}

	public static uint64 GetKnownAlignment(Value pointer, DataLayout layout, Instruction context = null, AssumptionCache assumptions = null,
		DominatorTree tree = null) => GetOrEnforceKnownAlignment(pointer, 0, layout, context, assumptions, tree);

	// Replacing uses

	public static int ReplaceNonLocalUsesWith(Instruction from, Value to)
	{
		int count = 0;
		for (let use in from.Uses)
		{
			if (((Instruction)use.mUser).mParent == from.mParent)
				continue;
			use.Set(to);
			count++;
		}
		return count;
	}

	/// Replaces the uses that shouldReplace accepts, and tells how many.
	public static int ReplaceUsesWithIf(Value from, Value to, delegate bool(Use*) shouldReplace)
	{
		int count = 0;
		for (let use in from.Uses)
		{
			if ((use.mUser.IntrinsicID == .FakeUse) || !shouldReplace(use))
				continue;
			use.Set(to);
			count++;
		}
		return count;
	}

	/// Replaces uses that are dominated by an edge.
	public static int ReplaceDominatedUsesWith(Value from, Value to, DominatorTree tree, BasicBlockEdge edge) =>
		ReplaceUsesWithIf(from, to, scope (use) => tree.Dominates(edge, use));

	/// Replaces uses that are dominated by the end of a block.
	public static int ReplaceDominatedUsesWith(Value from, Value to, DominatorTree tree, BasicBlock block) =>
		ReplaceUsesWithIf(from, to, scope (use) => IsDominatedByEnd(tree, block, use));

	public static int ReplaceDominatedUsesWithIf(Value from, Value to, DominatorTree tree, BasicBlockEdge edge, delegate bool(Use*, Value) shouldReplace) =>
		ReplaceUsesWithIf(from, to, scope (use) => tree.Dominates(edge, use) && shouldReplace(use, to));

	public static int ReplaceDominatedUsesWithIf(Value from, Value to, DominatorTree tree, BasicBlock block, delegate bool(Use*, Value) shouldReplace) =>
		ReplaceUsesWithIf(from, to, scope (use) => IsDominatedByEnd(tree, block, use) && shouldReplace(use, to));

	static bool IsDominatedByEnd(DominatorTree tree, BasicBlock block, Use* use)
	{
		// A phi node uses its value at the end of the incoming block.
		let user = (Instruction)use.mUser;
		if (let phi = user as PHINode)
			return tree.Dominates(block, phi.GetIncomingBlock(use));
		return tree.ProperlyDominates(block, user.mParent);
	}

	// Conditions

	/// Whether an operand may become the result of a phi node or select. Some have to be constants.
	public static bool CanReplaceOperandWithVariable(Instruction inst, int index)
	{
		let operand = inst.GetOperand(index);
		if (operand.mType.IsMetadata || operand.mType.IsTokenLike || operand.IsSwiftError)
			return false;
		if ((operand.IntrinsicID == .ProtectedFieldPtr) || inst.IsLifetimeStartOrEnd)
			return false;
		if (!(operand is Constant) && !(operand is InlineAsm))
			return true;
		switch (inst.mOpcode)
		{
		case .Call, .Invoke:
			let call = (CallBase)inst;
			if (call.IsInlineAsm)
				return false;
			let isIntrinsic = IsIntrinsicInst(call);
			if (index < call.mNumArgs)
			{
				if (isIntrinsic && (index >= call.mFunctionType.NumParams))
					return call.IntrinsicID == .ExperimentalStackmap;
				return (call.IntrinsicID != .Gcroot) && !call.ParamHasAttr(index, .ImmArg);
			}
			if (index != call.NumOperands - 1)
				// Bundles may rely on constants.
				return false;
			return !isIntrinsic;
		case .Switch, .ExtractValue: return index == 0;
		case .InsertValue: return index < 2;
		case .Alloca: return !((AllocaInst)inst).IsStatic;
		case .GetElementPtr:
			if (index == 0)
				return true;
			var step = GepTypes.GepTypeBegin(inst);
			for (int i < index)
			{
				if (step.IsStruct)
					return false;
				step++;
			}
			return true;
		default: return true;
		}
	}

	/// The opposite of a condition, reusing what is there.
	public static Value InvertCondition(Value condition)
	{
		if (let constant = condition as Constant)
			return ConstantExpr.Not(constant);
		Value inverted = null;
		if (PatternMatch.Match(condition, PatternMatch.m_Not(PatternMatch.m_Value(ref inverted))))
			return inverted;
		let inst = condition as Instruction;
		let parent = (inst != null) ? inst.mParent : ((Argument)condition).mFunc.mFirst;
		for (let user in condition.Users)
		{
			let candidate = user as Instruction;
			if ((candidate?.mParent == parent) && PatternMatch.Match(candidate, PatternMatch.m_Not(PatternMatch.m_Specific(condition))))
				return candidate;
		}
		let created = Instruction.CreateNot(condition);
		if ((inst != null) && !(inst is PHINode))
			created.InsertAfter(inst);
		else
			created.InsertBefore(parent.FirstInsertionPoint);
		parent.mFunc.mSymbols.SetName(created, scope $"{condition.Name}.inv");
		return created;
	}

	/// Code generation must not replace calls that sanitizers intercept by its own code.
	public static void MaybeMarkSanitizerLibraryCallNoBuiltin(CallBase call, TargetLibraryInfo library)
	{
		let func = call.CalledFunction;
		if ((func != null) && !func.mLinkage.IsLocal && !func.Name.IsEmpty && TargetLibraryInfo.GetLibFunc(func.Name, let known)
			&& library.Has(known) && HasOptimizedCodeGen(known) && (((func.GetFnAttribute(.Memory)?.mInt ?? 0xFFF) & 0xFFF) != 0))
			call.AddFnAttr(.NoBuiltin);
	}

	static bool HasOptimizedCodeGen(LibFunc func)
	{
		switch (func)
		{
		case .Acos, .Acosf, .Acosl, .Asin, .Asinf, .Asinl, .Atan2, .Atan2f, .Atan2l, .Atan, .Atanf, .Atanl, .Ceil, .Ceilf, .Ceill, .Copysign,
			.Copysignf, .Copysignl, .Cos, .Cosf, .Cosl, .Cosh, .Coshf, .Coshl, .Exp2, .Exp2f, .Exp2l, .Exp10, .Exp10f, .Exp10l, .Fabs, .Fabsf,
			.Fabsl, .Floor, .Floorf, .Floorl, .Fmax, .Fmaxf, .Fmaxl, .Fmin, .Fminf, .Fminl, .Ldexp, .Ldexpf, .Ldexpl, .Log2, .Log2f, .Log2l,
			.Memcmp, .Bcmp, .Strcmp, .Memcpy, .Memset, .Memmove, .Nearbyint, .Nearbyintf, .Nearbyintl, .Rint, .Rintf, .Rintl, .Round, .Roundf,
			.Roundl, .Sin, .Sinf, .Sinl, .Sinh, .Sinhf, .Sinhl, .Sqrt, .Sqrtf, .Sqrtl, .SqrtFinite, .SqrtfFinite, .SqrtlFinite, .Strcpy,
			.Stpcpy, .Strlen, .Strnlen, .Memchr, .Mempcpy, .Tan, .Tanf, .Tanl, .Tanh, .Tanhf, .Tanhl, .Trunc, .Truncf, .Truncl:
			return true;
		default: return false;
		}
	}
}

/// The flags that all operations of a chain allow for the operations that replace it.
struct OverflowTracking
{
	public bool mHasNUW = true;
	public bool mHasNSW = true;
	public bool mIsDisjoint = true;
	public bool mAllKnownNonNegative = true;
	public bool mAllKnownNonZero = true;

	public void MergeFlags(Instruction inst) mut
	{
		if (IsOverflowingBinaryOperator(inst))
		{
			mHasNUW &= inst.HasNoUnsignedWrap;
			mHasNSW &= inst.HasNoSignedWrap;
		}
		if (inst.mOpcode == .Or)
			mIsDisjoint &= inst.IsDisjoint;
	}

	public void ApplyFlags(Instruction inst)
	{
		inst.mFlags = .None;
		if ((inst.mOpcode == .Add) || ((inst.mOpcode == .Mul) && mAllKnownNonZero))
		{
			inst.SetHasNoUnsignedWrap(mHasNUW);
			inst.SetHasNoSignedWrap(mHasNSW && (mAllKnownNonNegative || mHasNUW));
		}
		if (inst.mOpcode == .Or)
			inst.SetIsDisjoint(mIsDisjoint);
	}
}
