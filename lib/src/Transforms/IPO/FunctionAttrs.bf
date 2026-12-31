// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/IPO/FunctionAttrs.cpp, without the part for ThinLTO
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.IPO;

/// Derives attributes of functions that call each other from their bodies.
class FunctionAttrs
{
	SetVector<IRFunction> mFuncs;
	public HashSet<IRFunction> mChanged = new .() ~ delete _;
	AnalysisManager mAnalyses;

	public this(SetVector<IRFunction> funcs, AnalysisManager analyses)
	{
		mFuncs = funcs;
		mAnalyses = analyses;
	}

	public void Run(bool onlyArguments)
	{
		if (mFuncs.IsEmpty)
			return;
		if (onlyArguments)
		{
			AddArgumentAttrs(true);
			return;
		}
		AddReturned();
		AddMemory();
		AddArgumentAttrs(false);
		RemoveConvergent();
		AddNoReturn();
		AddCold();
		AddWillReturn();
		AddNoUndef();
		AddNoAlias();
		AddNonNull();
		AddFromInstructions();
		AddNoRecurse();
		for (let func in mFuncs)
		{
			if (InferFunctionAttrsPass.InferFromOthers(func))
				mChanged.Add(func);
		}
	}

	bool IsMember(IRFunction func) => (func != null) && mFuncs.Contains(func);

	void Add(IRFunction func, AttrKind kind)
	{
		func.AddFnAttr(kind);
		mChanged.Add(func);
	}

	// Memory

	static void AddAccess(ref ModRefEffects effects, MemoryLocation location, ModRefInfo access, AAResults aliases)
	{
		let access = access & aliases.GetModRefInfoMask(location, true);
		if (access.IsNone)
			return;
		let object = ValueTracking.GetUnderlyingObjectAggressive(location.mPtr);
		if (object is AllocaInst)
			return;
		if (object is Argument)
		{
			effects = effects | .ArgMemOnly(access);
			return;
		}
		// It could be based on an argument after all.
		if (!AAResults.IsIdentifiedObject(object))
			effects = effects | .ArgMemOnly(access);
		effects = effects | .Only(.ErrnoMem, access) | .Only(.Other, access);
	}

	static void AddArguments(ref ModRefEffects effects, CallBase call, ModRefInfo access, AAResults aliases)
	{
		for (int i < call.mNumArgs)
		{
			let arg = call.GetOperand(i);
			if (arg.mType.ScalarType.IsPointer)
				AddAccess(ref effects, .GetBeforeOrAfter(arg, .(call)), access, aliases);
		}
	}

	/// The accesses of the body. Those of members through the arguments of calls to members are returned separately.
	ModRefEffects GetEffects(IRFunction func, bool thisBody, AAResults aliases, ref ModRefEffects recursive)
	{
		let original = aliases.GetEffects(func);
		if (original.DoesNotAccessMemory || !thisBody)
			return original;
		ModRefEffects effects = .None;
		// The arguments are read by the call.
		if (func.mAttributes.HasAnyParam(.InAlloca, ?) || func.mAttributes.HasAnyParam(.Preallocated, ?))
			effects = .ArgMemOnly();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (let call = inst as CallBase)
				{
					if (!call.HasOperandBundles && IsMember(call.CalledFunction))
					{
						AddArguments(ref recursive, call, .ModRef, aliases);
						continue;
					}
					let callEffects = aliases.GetEffects(call);
					if (callEffects.DoesNotAccessMemory || (call.IntrinsicBase == "llvm.pseudoprobe"))
						continue;
					effects = effects | callEffects.Without(.ArgMem);
					// Other memory may be that of an argument that was captured.
					effects = effects | .ArgMemOnly(callEffects[.Other]);
					let argAccess = callEffects[.ArgMem];
					if (!argAccess.IsNone)
						AddArguments(ref effects, call, argAccess, aliases);
					continue;
				}
				ModRefInfo access = .NoModRef;
				if (inst.MayWriteMemory)
					access |= .Mod;
				if (inst.MayReadMemory)
					access |= .Ref;
				if (access.IsNone)
					continue;
				let location = MemoryLocation.GetOrNone(inst);
				if (!location.HasValue)
				{
					effects = effects | .Uniform(access);
					continue;
				}
				if (inst.IsVolatile)
					effects = effects | .InaccessibleMemOnly(access);
				AddAccess(ref effects, location.Value, access, aliases);
			}
		}
		return original & effects;
	}

	/// What the body of the function does to memory.
	public static ModRefEffects ComputeBodyEffects(IRFunction func, AnalysisManager analyses)
	{
		ModRefEffects recursive = .None;
		return scope FunctionAttrs(scope SetVector<IRFunction>(), analyses).GetEffects(func, true, analyses.Get<AAResults>(func), ref recursive);
	}

	void AddMemory()
	{
		ModRefEffects effects = .None, recursive = .None;
		for (let func in mFuncs)
		{
			effects = effects | GetEffects(func, func.HasExactDefinition, mAnalyses.Get<AAResults>(func), ref recursive);
			if (effects.mBits == ModRefEffects.Unknown.mBits)
				return;
		}
		let argAccess = effects[.ArgMem];
		if (!argAccess.IsNone)
			effects = effects | (recursive & .Uniform(argAccess));
		for (let func in mFuncs)
		{
			let old = func.Effects;
			let result = effects & old;
			if (result.mBits == old.mBits)
				continue;
			func.Effects = result;
			if (!result[.ArgMem].IsMod)
			{
				for (int i < func.mArgs.Count)
					func.RemoveParamAttr(i, .Writable);
			}
			mChanged.Add(func);
		}
	}

	// Arguments

	void AddReturned()
	{
		for (let func in mFuncs)
		{
			if (!func.HasExactDefinition || func.ReturnType.IsVoid || func.mAttributes.HasAnyParam(.Returned, ?))
				continue;
			Argument returned = null;
			for (let block in func.Blocks)
			{
				let terminator = block.Terminator;
				if (terminator.mOpcode != .Ret)
					continue;
				let value = terminator.GetOperand(0).StripPointerCasts() as Argument;
				if ((value == null) || (value.mType != func.ReturnType) || ((returned != null) && (returned != value)))
				{
					returned = null;
					break;
				}
				returned = value;
			}
			if (returned == null)
				continue;
			func.AddParamAttr(returned.mIndex, .Returned);
			mChanged.Add(func);
		}
	}

	/// Finds the captures of an argument, except for those by calls to members, which it collects.
	class UsesTracker : CaptureTracker
	{
		public FunctionAttrs mAttrs;
		/// Of the result, and all others.
		public CaptureComponents mReturned, mOther;
		public List<Argument> mUses = new .() ~ delete _;

		public CaptureComponents Components => mReturned | mOther;

		public override void TooManyUses()
		{
			mReturned = .All;
			mOther = .All;
		}

		public override Action Captured(Use* use, UseCaptureInfo info)
		{
			let call = use.mUser as CallBase;
			if ((call == null) && (((Instruction)use.mUser).mOpcode == .Ret))
				mReturned |= info.mUse;
			else
			{
				let callee = call?.CalledFunction;
				let index = use.OperandIndex;
				if ((callee != null) && callee.HasExactDefinition && mAttrs.IsMember(callee) && (index < call.mNumArgs) && (index < callee.mArgs.Count))
				{
					mUses.Add(callee.mArgs[index]);
					return .ContinueIgnoringReturn;
				}
				mOther |= info.mUse;
				mReturned |= info.mUse;
			}
			return (mOther == .All) ? .Stop : .Continue;
		}
	}

	class ArgumentNode
	{
		public Argument mArg;
		public CaptureComponents mCaptured;
		public List<ArgumentNode> mUses = new .() ~ delete _;
		public int mNumber, mLowLink;
	}

	/// The bits as in the captures attribute.
	static uint64 GetCaptureInfo(Argument arg) => arg.GetAttribute(.Captures)?.mInt ?? 0xFF;
	static uint64 Encode(CaptureComponents returned, CaptureComponents other) => ((uint64)returned << 4) | (uint64)other;

	void SetCaptureInfo(Argument arg, uint64 info)
	{
		arg.mFunc.AddParamAttr(arg.mIndex, .Captures, info);
		mChanged.Add(arg.mFunc);
	}

	/// What the uses of the argument do to its memory: .ReadNone, .ReadOnly, .WriteOnly or null. Calls that pass it on as one of the given
	/// arguments do not count.
	static AttrKind? GetAccess(Argument arg, HashSet<Argument> known)
	{
		if (arg.HasAttribute(.InAlloca) || arg.HasAttribute(.Preallocated))
			return null;
		let work = scope List<Use*>();
		let visited = scope HashSet<Use*>();
		void AddUses(Value value)
		{
			for (let use in value.Uses)
			{
				if (visited.Add(use))
					work.Add(use);
			}
		}
		AddUses(arg);
		bool isRead = false, isWritten = false;
		while (!work.IsEmpty)
		{
			if (isRead && isWritten)
				return null;
			let use = work.PopBack();
			let inst = (Instruction)use.mUser;
			switch (inst.mOpcode)
			{
			case .BitCast, .GetElementPtr, .PHI, .Select, .AddrSpaceCast: AddUses(inst);
			case .Call, .Invoke:
				let call = (CallBase)inst;
				if (call.IsCallee(use))
				{
					isRead = true;
					continue;
				}
				let index = use.OperandIndex;
				if (ValueTracking.IsIntrinsicReturningPointerAliasingArgumentWithoutCapturing(call, false))
					AddUses(call);
				else
				{
					let info = call.GetCaptureInfo(index);
					if (((CaptureComponents)((info | (info >> 4)) & 15)).AnyProvenance)
					{
						if (!call.OnlyReadsMemory())
							return null;
						if (!call.mType.IsVoid)
							AddUses(call);
					}
				}
				let access = ModRefEffects(call.MemoryEffects)[.ArgMem];
				if (access.IsNone)
					continue;
				let callee = call.CalledFunction;
				if ((callee != null) && (index < call.mNumArgs) && (index < callee.mArgs.Count) && known.Contains(callee.mArgs[index]))
					continue;
				let isArg = index < call.mNumArgs;
				if (isArg && call.ParamHasAttr(index, .ReadNone))
					continue;
				if (!access.IsMod || call.OnlyReadsMemory(index))
					isRead = true;
				else if (!access.IsRef || (isArg && call.ParamHasAttr(index, .WriteOnly)))
					isWritten = true;
				else
					return null;
			case .Load:
				if (inst.IsVolatile)
					return null;
				isRead = true;
			case .Store:
				// The pointer may be stored itself.
				if ((inst.GetOperand(0) == use.mValue) || inst.IsVolatile)
					return null;
				isWritten = true;
			case .ICmp, .Ret:
			default: return null;
			}
		}
		if (isRead && isWritten)
			return null;
		return isRead ? .ReadOnly : isWritten ? .WriteOnly : .ReadNone;
	}

	void AddAccess(Argument arg, AttrKind kind)
	{
		if (arg.HasAttribute(kind))
			return;
		let func = arg.mFunc;
		func.mAttributes.RemoveParam(arg.Context, arg.mIndex, .WriteOnly, .ReadOnly, .ReadNone);
		if (kind != .WriteOnly)
			func.RemoveParamAttr(arg.mIndex, .Writable);
		func.AddParamAttr(arg.mIndex, kind);
		mChanged.Add(func);
	}

	void AddAccess(Argument arg)
	{
		let access = GetAccess(arg, scope HashSet<Argument>()..Add(arg));
		if (access.HasValue)
			AddAccess(arg, access.Value);
	}

	/// Arguments that are passed on in any case where null is not allowed are not null.
	void AddNonNullFromCalls(IRFunction func)
	{
		for (let inst in func.mFirst.Instructions)
		{
			let call = inst as CallBase;
			let callee = call?.CalledFunction;
			if (callee != null)
			{
				for (let param in callee.mArgs)
				{
					if (!param.HasNonNullAttr(false))
						continue;
					let arg = call.GetOperand(param.mIndex) as Argument;
					if ((arg == null) || arg.HasNonNullAttr())
						continue;
					func.AddParamAttr(arg.mIndex, .NonNull);
					mChanged.Add(func);
				}
			}
			if (!ValueTracking.IsGuaranteedToTransferExecutionToSuccessor(inst))
				break;
		}
	}

	void AddArgumentAttrs(bool skipInitializes)
	{
		let nodes = scope Dictionary<Argument, ArgumentNode>();
		defer
		{
			for (let node in nodes.Values)
				delete node;
		}
		let roots = scope List<ArgumentNode>();
		ArgumentNode GetNode(Argument arg)
		{
			if (nodes.TryAdd(arg, ?, var node))
			{
				*node = new .() { mArg = arg };
				roots.Add(*node);
			}
			return *node;
		}

		for (let func in mFuncs)
		{
			if (!func.HasExactDefinition)
				continue;
			AddNonNullFromCalls(func);
			// Nothing can come out of it.
			if (func.OnlyReadsMemory && func.HasFnAttribute(.NoUnwind) && func.WillReturn && func.ReturnType.IsVoid)
			{
				for (let arg in func.mArgs)
				{
					if (arg.mType.IsPointer && (GetCaptureInfo(arg) != 0))
						SetCaptureInfo(arg, 0);
				}
				continue;
			}
			for (let arg in func.mArgs)
			{
				if (!arg.mType.IsPointer)
					continue;
				bool hasOtherUses = false;
				let original = GetCaptureInfo(arg);
				if (original != 0)
				{
					let tracker = scope UsesTracker() { mAttrs = this };
					CaptureTracking.Track(arg, tracker);
					let info = Encode(tracker.mReturned, tracker.mOther) & original;
					if (info != original)
					{
						if (tracker.mUses.IsEmpty)
							SetCaptureInfo(arg, info);
						else
						{
							// Whether the members capture it is not known yet.
							let node = GetNode(arg);
							node.mCaptured = (.)((info | (info >> 4)) & 15);
							for (let use in tracker.mUses)
							{
								node.mUses.Add(GetNode(use));
								hasOtherUses |= use != arg;
							}
						}
					}
				}
				if (!hasOtherUses && !arg.OnlyReadsMemory)
					AddAccess(arg);
				if (!skipInitializes && !arg.OnlyReadsMemory && ArgumentInitializes.Infer(arg))
					mChanged.Add(func);
			}
		}

		// Those that are used by others come first.
		int nextNumber = 1;
		let pending = scope List<ArgumentNode>();
		let stack = scope List<(ArgumentNode mNode, int mUse)>();
		for (let root in roots)
		{
			if (root.mNumber != 0)
				continue;
			root.mNumber = root.mLowLink = nextNumber++;
			pending.Add(root);
			stack.Add((root, 0));
			while (!stack.IsEmpty)
			{
				var (node, use) = stack.PopBack();
				if (use < node.mUses.Count)
				{
					let child = node.mUses[use];
					stack.Add((node, use + 1));
					if (child.mNumber == 0)
					{
						child.mNumber = child.mLowLink = nextNumber++;
						pending.Add(child);
						stack.Add((child, 0));
					}
					else if (child.mNumber > 0)
						node.mLowLink = Math.Min(node.mLowLink, child.mNumber);
					continue;
				}
				if (!stack.IsEmpty)
				{
					let parent = stack.Back.mNode;
					parent.mLowLink = Math.Min(parent.mLowLink, node.mLowLink);
				}
				if (node.mLowLink != node.mNumber)
					continue;
				let members = scope List<ArgumentNode>();
				ArgumentNode member;
				repeat
				{
					member = pending.PopBack();
					member.mNumber = -1;
					members.Add(member);
				}
				while (member != node);
				HandleCycle(members);
			}
		}
	}

	/// Arguments that are passed on as each other.
	void HandleCycle(List<ArgumentNode> nodes)
	{
		if (nodes.Count == 1)
		{
			let node = nodes[0];
			// Only passed on as itself.
			if ((node.mUses.Count == 1) && (node.mUses[0] == node))
			{
				let original = GetCaptureInfo(node.mArg);
				let info = Encode(node.mCaptured, node.mCaptured) & original;
				if (info != original)
					SetCaptureInfo(node.mArg, info);
				AddAccess(node.mArg);
			}
			return;
		}

		let args = scope HashSet<Argument>();
		for (let node in nodes)
			args.Add(node.mArg);
		CaptureComponents captured = .None;
		for (let node in nodes)
		{
			// Upstream only looks at the first use.
			if (!node.mUses.IsEmpty)
			{
				let use = node.mUses[0];
				let info = GetCaptureInfo(use.mArg);
				captured |= args.Contains(use.mArg) ? use.mCaptured : (.)((info | (info >> 4)) & 15);
			}
			if (captured == .All)
				break;
		}
		if (captured != .All)
		{
			for (let node in nodes)
			{
				let original = GetCaptureInfo(node.mArg);
				let info = Encode(node.mCaptured | captured, node.mCaptured | captured) & original;
				if (info != original)
					SetCaptureInfo(node.mArg, info);
			}
		}
		if (captured.AnyProvenance)
		{
			for (let node in nodes)
				AddAccess(node.mArg);
			return;
		}
		AttrKind access = .ReadNone;
		for (let node in nodes)
		{
			let other = GetAccess(node.mArg, args);
			if (!other.HasValue)
				return;
			if ((access != other.Value) && (access != .ReadNone) && (other.Value != .ReadNone))
				return;
			if (access == .ReadNone)
				access = other.Value;
		}
		for (let node in nodes)
			AddAccess(node.mArg, access);
	}

	// Results

	/// The values that are returned, seen through what test accepts. It returns false to give up, and adds more values otherwise.
	static bool VisitReturned(IRFunction func, delegate bool(Value, SetVector<Value>) test)
	{
		let values = scope SetVector<Value>();
		for (let block in func.Blocks)
		{
			if (block.Terminator.mOpcode == .Ret)
				values.Add(block.Terminator.GetOperand(0));
		}
		for (int i = 0; i < values.Count; i++)
		{
			if (!test(values[i], values))
				return false;
		}
		return true;
	}

	/// The result is new memory that nothing else knows.
	bool IsMallocLike(IRFunction func) => VisitReturned(func, scope (value, values) =>
		{
			if (let constant = value as Constant)
				return constant.IsNullValue || (constant is UndefValue);
			let inst = value as Instruction;
			if (inst == null)
				return false;
			switch (inst.mOpcode)
			{
			case .BitCast, .GetElementPtr, .AddrSpaceCast:
				values.Add(inst.GetOperand(0));
				return true;
			case .Select:
				values.Add(inst.GetOperand(1));
				values.Add(inst.GetOperand(2));
				return true;
			case .PHI:
				for (let incoming in ((PHINode)inst).IncomingValues)
					values.Add(incoming);
				return true;
			case .Alloca:
			case .Call, .Invoke:
				let call = (CallBase)inst;
				if (!call.HasRetAttr(.NoAlias) && !IsMember(call.CalledFunction))
					return false;
			default: return false;
			}
			return !CaptureTracking.MayBeCaptured(value, false).Anything;
		});

	void AddNoAlias()
	{
		for (let func in mFuncs)
		{
			if (func.HasRetAttribute(.NoAlias))
				continue;
			if (!func.HasExactDefinition)
				return;
			if (func.ReturnType.IsPointer && !IsMallocLike(func))
				return;
		}
		for (let func in mFuncs)
		{
			if (func.HasRetAttribute(.NoAlias) || !func.ReturnType.IsPointer)
				continue;
			func.AddRetAttr(.NoAlias);
			mChanged.Add(func);
		}
	}

	/// Sets speculative if this only holds when it does for the members.
	bool IsReturnNonNull(IRFunction func, ref bool speculative)
	{
		let query = SimplifyQuery(func.mModule.mDataLayout);
		bool dependsOnMembers = false;
		let result = VisitReturned(func, scope [&] (value, values) =>
			{
				if (ValueTracking.IsKnownNonZero(value, query))
					return true;
				let inst = value as Instruction;
				if (inst == null)
					return false;
				switch (inst.mOpcode)
				{
				case .GetElementPtr:
					if (!inst.IsInBounds)
						return false;
					values.Add(inst.GetOperand(0));
					return true;
				case .BitCast, .AddrSpaceCast:
					values.Add(inst.GetOperand(0));
					return true;
				case .Select:
					values.Add(inst.GetOperand(1));
					values.Add(inst.GetOperand(2));
					return true;
				case .PHI:
					for (let incoming in ((PHINode)inst).IncomingValues)
						values.Add(incoming);
					return true;
				case .Call, .Invoke:
					if (!IsMember(((CallBase)inst).CalledFunction))
						return false;
					dependsOnMembers = true;
					return true;
				default: return false;
				}
			});
		speculative = dependsOnMembers;
		return result;
	}

	void AddNonNull()
	{
		bool allNonNull = true;
		for (let func in mFuncs)
		{
			if (func.HasRetAttribute(.NonNull))
				continue;
			if (!func.HasExactDefinition)
				return;
			if (!func.ReturnType.IsPointer)
				continue;
			bool speculative = false;
			if (!IsReturnNonNull(func, ref speculative))
				allNonNull = false;
			else if (!speculative)
			{
				func.AddRetAttr(.NonNull);
				mChanged.Add(func);
			}
		}
		if (!allNonNull)
			return;
		for (let func in mFuncs)
		{
			if (func.HasRetAttribute(.NonNull) || !func.ReturnType.IsPointer)
				continue;
			func.AddRetAttr(.NonNull);
			mChanged.Add(func);
		}
	}

	void AddNoUndef()
	{
		for (let func in mFuncs)
		{
			let attrs = func.mAttributes;
			if (attrs.HasRet(.NoUndef))
				continue;
			if (!func.HasExactDefinition)
				return;
			// Its instrumentation has to know whether results are passed with their shadow.
			if (func.HasFnAttribute(.SanitizeMemory) || func.ReturnType.IsVoid)
				continue;
			let layout = func.mModule.mDataLayout;
			bool holds = true;
			for (let block in func.Blocks)
			{
				if (block.Terminator.mOpcode != .Ret)
					continue;
				let value = block.Terminator.GetOperand(0);
				// Attributes that do not hold make poison, which would be undefined behavior then.
				let align = attrs.mRet?.Get(.Alignment);
				let range = attrs.mRet?.Get(.Range);
				holds = ValueTracking.IsGuaranteedNotToBeUndefOrPoison(value)
					&& (!attrs.HasRet(.NonNull) || ValueTracking.IsKnownNonZero(value, SimplifyQuery(layout)))
					&& ((align == null) || (value.GetPointerAlignment(layout) >= align.mInt))
					&& ((range == null) || ConstantRange(range.mBounds[0], range.mBounds[1]).Contains(ValueTracking.ComputeConstantRange(value, false)));
				if (!holds)
					break;
			}
			if (!holds)
				continue;
			func.AddRetAttr(.NoUndef);
			mChanged.Add(func);
		}
	}

	// The function as a whole

	struct Inference
	{
		public AttrKind mKind;
		public function bool(IRFunction func) mSkip;
		public function bool(FunctionAttrs self, Instruction inst) mBreaks;
		public bool mRequiresExactDefinition;

		public this(AttrKind kind, function bool(IRFunction) skip, function bool(FunctionAttrs, Instruction) breaks, bool requiresExactDefinition)
		{
			mKind = kind;
			mSkip = skip;
			mBreaks = breaks;
			mRequiresExactDefinition = requiresExactDefinition;
		}
	}

	/// Leaves the attributes that no instruction speaks against.
	void Infer(List<Inference> inferences)
	{
		for (let func in mFuncs)
		{
			if (inferences.IsEmpty)
				return;
			inferences.RemoveAll(scope (item) => !item.mSkip(func) && (func.IsDeclaration || (item.mRequiresExactDefinition && !func.HasExactDefinition)));
			let here = scope List<Inference>();
			for (let item in inferences)
			{
				if (!item.mSkip(func))
					here.Add(item);
			}
			if (here.IsEmpty)
				continue;
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					for (int i = here.Count - 1; i >= 0; i--)
					{
						if (!here[i].mBreaks(this, inst))
							continue;
						let kind = here[i].mKind;
						here.RemoveAt(i);
						inferences.RemoveAll(scope (item) => item.mKind == kind);
					}
				}
				if (here.IsEmpty)
					break;
			}
		}
	}

	void RemoveConvergent()
	{
		let inferences = scope List<Inference>();
		inferences.Add(.(.Convergent, (func) => !func.IsConvergent, (self, inst) =>
			{
				let call = inst as CallBase;
				return (call != null) && call.IsConvergent && !self.IsMember(call.CalledFunction);
			}, false));
		Infer(inferences);
		if (inferences.IsEmpty)
			return;
		for (let func in mFuncs)
		{
			if (!func.IsConvergent)
				continue;
			func.RemoveFnAttr(.Convergent);
			mChanged.Add(func);
		}
	}

	/// Including the search for a handler, for which cleanups are transparent.
	static bool MayThrowOrSearch(Instruction inst)
	{
		if (inst.mOpcode == .CleanupPad)
			return true;
		if ((inst.mOpcode == .Invoke) && (let pad = inst.GetSuccessor(1).FirstNonPhi as LandingPadInst) && pad.mCleanup)
			return true;
		return inst.MayThrow;
	}

	static bool IsOrderedAtomic(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Fence: return !(((MemoryInst)inst).mSyncScope?.Equals("singlethread") ?? false);
		case .AtomicCmpXchg, .AtomicRMW: return true;
		case .Load, .Store:
			let access = (MemoryInst)inst;
			return access.IsAtomic && (access.mOrdering > .Unordered);
		default: return false;
		}
	}

	void AddFromInstructions()
	{
		let inferences = scope List<Inference>();
		inferences.Add(.(.NoUnwind, (func) => func.HasFnAttribute(.NoUnwind), (self, inst) =>
			MayThrowOrSearch(inst) && !((inst.mOpcode == .Call) && self.IsMember(((CallBase)inst).CalledFunction)), true));
		inferences.Add(.(.NoFree, (func) => func.HasFnAttribute(.NoFree), (self, inst) =>
			{
				let call = inst as CallBase;
				return (call != null) && !call.HasFnAttr(.NoFree) && !self.IsMember(call.CalledFunction);
			}, true));
		inferences.Add(.(.NoSync, (func) => func.HasNoSync, (self, inst) =>
			{
				let call = inst as CallBase;
				if (((call != null) ? call.IsVolatileIntrinsic : inst.IsVolatile) || IsOrderedAtomic(inst))
					return true;
				return (call != null) && !call.HasFnAttr(.NoSync) && !call.IsMemSet && !call.IsMemTransfer && !self.IsMember(call.CalledFunction);
			}, true));
		Infer(inferences);
		for (let func in mFuncs)
		{
			for (let item in inferences)
			{
				if (!item.mSkip(func))
					Add(func, item.mKind);
			}
		}
	}

	public static bool MayHaveRecursiveCallee(IRFunction func, bool anyAddressIsTaken = true)
	{
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if (call == null)
					continue;
				let callee = call.CalledFunction;
				if ((callee == null) || (callee == func))
					return true;
				if (callee.HasFnAttribute(.NoRecurse) || !anyAddressIsTaken || (callee.IsDeclaration && callee.HasFnAttribute(.NoCallback)))
					continue;
				return true;
			}
		}
		return false;
	}

	void AddNoRecurse()
	{
		if (mFuncs.Count != 1)
			return;
		let func = mFuncs[0];
		if (func.HasExactDefinition && !func.HasFnAttribute(.NoRecurse) && !MayHaveRecursiveCallee(func))
			Add(func, .NoRecurse);
	}

	static bool CanReturn(IRFunction func)
	{
		let work = scope SetVector<BasicBlock>();
		work.Add(func.mFirst);
		for (int i = 0; i < work.Count; i++)
		{
			let terminator = work[i].Terminator;
			if (terminator.mOpcode == .Ret)
			{
				bool returns = true;
				for (let inst in work[i].Instructions)
					returns &= !((inst is CallBase) && ((CallBase)inst).DoesNotReturn);
				if (returns)
					return true;
			}
			for (int j < terminator.NumSuccessors)
				work.Add(terminator.GetSuccessor(j));
		}
		return false;
	}

	void AddNoReturn()
	{
		for (let func in mFuncs)
		{
			if (func.HasExactDefinition && !func.HasFnAttribute(.Naked) && !func.HasFnAttribute(.NoReturn) && !CanReturn(func))
				Add(func, .NoReturn);
		}
	}

	/// Any way to an exit or around a loop has a cold call.
	static bool AllPathsGoThroughCold(IRFunction func)
	{
		let isCold = scope Dictionary<BasicBlock, bool>();
		let work = scope List<BasicBlock>();
		isCold[func.mFirst] = false;
		work.Add(func.mFirst);
		while (!work.IsEmpty)
		{
			let block = work.PopBack();
			bool hasColdCall = false;
			for (let inst in block.Instructions)
				hasColdCall |= (inst is CallBase) && ((CallBase)inst).HasFnAttr(.Cold);
			if (hasColdCall)
			{
				isCold[block] = true;
				continue;
			}
			let terminator = block.Terminator;
			if (terminator.NumSuccessors == 0)
				return false;
			for (int i < terminator.NumSuccessors)
			{
				let successor = terminator.GetSuccessor(i);
				if (isCold.TryGetValue(successor, let known))
				{
					if (!known)
						return false;
					continue;
				}
				isCold[successor] = false;
				work.Add(successor);
			}
		}
		return true;
	}

	void AddCold()
	{
		for (let func in mFuncs)
		{
			if (func.HasExactDefinition && !func.HasFnAttribute(.Naked) && !func.HasFnAttribute(.Cold) && !func.HasFnAttribute(.Hot) && AllPathsGoThroughCold(func))
				Add(func, .Cold);
		}
	}

	static bool HasBackedge(IRFunction func)
	{
		let isActive = scope Dictionary<BasicBlock, bool>();
		let stack = scope List<(BasicBlock mBlock, int mSuccessor)>();
		isActive[func.mFirst] = true;
		stack.Add((func.mFirst, 0));
		while (!stack.IsEmpty)
		{
			let (block, index) = stack.PopBack();
			if (index == block.Terminator.NumSuccessors)
			{
				isActive[block] = false;
				continue;
			}
			stack.Add((block, index + 1));
			let successor = block.Terminator.GetSuccessor(index);
			if (isActive.TryGetValue(successor, let active))
			{
				if (active)
					return true;
				continue;
			}
			isActive[successor] = true;
			stack.Add((successor, 0));
		}
		return false;
	}

	static bool IsWillReturn(IRFunction func)
	{
		if (!func.HasExactDefinition)
			return false;
		if ((func.HasFnAttribute(.MustProgress) || func.WillReturn) && func.OnlyReadsMemory)
			return true;
		if (func.IsDeclaration || HasBackedge(func))
			return false;
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.WillReturn)
					return false;
			}
		}
		return true;
	}

	void AddWillReturn()
	{
		for (let func in mFuncs)
		{
			if (!func.WillReturn && IsWillReturn(func))
				Add(func, .WillReturn);
		}
	}
}

/// Finds the memory behind an argument that is written before anything else happens to it.
static class ArgumentInitializes
{
	enum Access { Write, WriteWithSideEffect, Read, Unknown }

	class Info
	{
		public Instruction mInst;
		public Access mAccess;
		public ConstantRangeList mRanges = new .() ~ delete _;
	}

	class BlockInfo
	{
		public List<Info> mInsts = new .() ~ DeleteContainerAndItems!(_);
		public bool mHasUnknown;
	}

	static void AddRange(Info info, int64? offset, int64 size)
	{
		if (!offset.HasValue || (size <= 0))
			return;
		let end = offset.Value &+ size;
		if (end > offset.Value)
			info.mRanges.Insert(offset.Value, end);
	}

	static void Classify(Info info, Use* use, int64? offset, DataLayout layout)
	{
		let inst = info.mInst;
		info.mAccess = .Unknown;
		let index = use.OperandIndex;
		void AddType(IRType type)
		{
			if (!type.IsScalable)
				AddRange(info, offset, (.)layout.StoreSize(type));
		}
		if (inst.mOpcode == .Store)
		{
			if (inst.IsSimpleAccess && (index == 1))
			{
				AddType(inst.GetOperand(0).mType);
				info.mAccess = .Write;
			}
			return;
		}
		if (inst.mOpcode == .Load)
		{
			if (inst.IsSimpleAccess)
			{
				AddType(inst.mType);
				if (!info.mRanges.IsEmpty)
					info.mAccess = .Read;
			}
			return;
		}
		let call = inst as CallBase;
		if (call == null)
			return;
		if (call.IsMemSet || call.IsMemTransfer)
		{
			if (call.IsVolatileMemIntrinsic)
				return;
			if ((index == 0) || (call.IsMemTransfer && (index == 1)))
			{
				if (let length = call.GetOperand(2) as ConstantInt)
					AddRange(info, offset, length.mValue.SExtValue);
				if (index == 0)
					info.mAccess = .Write;
				else if (!info.mRanges.IsEmpty)
					info.mAccess = .Read;
			}
			else if (call.IsMemSet)
				info.mAccess = .Write;
			return;
		}
		if ((index >= call.mNumArgs) || call.ParamHasAttr(index, .ByVal) || !offset.HasValue)
			return;
		let attr = call.GetParamAttr(index, .Initializes);
		if (attr == null)
			return;
		let onlyWrites = call.ParamHasAttr(index, .WriteOnly) || call.ParamHasAttr(index, .ReadNone);
		info.mAccess = (onlyWrites && call.DoesNotCapture(index)) ? .Write : .WriteWithSideEffect;
		for (int i = 0; i < attr.mBounds.Count; i += 2)
			info.mRanges.Insert(attr.mBounds[i].SExtValue + offset.Value, attr.mBounds[i + 1].SExtValue + offset.Value);
	}

	/// Adds the attribute. Returns whether it changed.
	public static bool Infer(Argument arg)
	{
		let func = arg.mFunc;
		let layout = func.mModule.mDataLayout;
		let blocks = scope Dictionary<BasicBlock, BlockInfo>();
		defer
		{
			for (let info in blocks.Values)
				delete info;
		}
		bool hasWrite = false, hasOtherWrite = false;
		let work = scope List<(Use* mUse, int64? mOffset)>();
		for (let use in arg.Uses)
			work.Add((use, (int64?)0));
		while (!work.IsEmpty)
		{
			let (use, offset) = work.PopBack();
			let user = use.mUser;
			if (InstCast.IsGEPOperator(user))
			{
				int64? newOffset = null;
				if (offset.HasValue)
				{
					var delta = APInt(layout.IndexBits(arg.mType.AddressSpace), 0);
					if (user.AccumulateConstantOffset(layout, ref delta))
						newOffset = offset.Value + delta.SExtValue;
				}
				for (let next in user.Uses)
					work.Add((next, newOffset));
				continue;
			}
			let inst = (Instruction)user;
			if (blocks.TryAdd(inst.mParent, ?, var place))
				*place = new .();
			let blockInfo = *place;
			Info info = null;
			for (let known in blockInfo.mInsts)
			{
				if (known.mInst == inst)
					info = known;
			}
			if (info != null)
			{
				// Uses the argument more than once.
				info.mAccess = .Unknown;
				info.mRanges.Clear();
				blockInfo.mHasUnknown = true;
				continue;
			}
			info = new .() { mInst = inst };
			blockInfo.mInsts.Add(info);
			Classify(info, use, offset, layout);
			blockInfo.mHasUnknown |= info.mAccess == .Unknown;
			if (((info.mAccess == .Write) || (info.mAccess == .WriteWithSideEffect)) && !info.mRanges.IsEmpty)
			{
				hasWrite = true;
				hasOtherWrite |= !inst.mParent.IsEntry;
			}
		}
		if (!hasWrite)
			return false;

		let initialized = scope Dictionary<BasicBlock, ConstantRangeList>();
		defer
		{
			for (let ranges in initialized.Values)
				delete ranges;
		}
		void Visit(BasicBlock block, ConstantRangeList ranges)
		{
			blocks.TryGetValue(block, let info);
			if ((info == null) || !info.mHasUnknown)
			{
				let terminator = block.Terminator;
				for (int i < terminator.NumSuccessors)
				{
					if (!initialized.TryGetValue(terminator.GetSuccessor(i), let other))
					{
						ranges.Clear();
						break;
					}
					if (i == 0)
						ranges.Set(other);
					else
						ranges.IntersectWith(other);
				}
			}
			if (info == null)
				return;
			for (var inst = block.mLast; inst != null; inst = inst.mPrev)
			{
				for (let use in info.mInsts)
				{
					if (use.mInst != inst)
						continue;
					if ((use.mAccess == .Unknown) || (use.mAccess == .WriteWithSideEffect))
						ranges.Clear();
					if (use.mAccess == .Read)
					{
						for (let (start, end) in use.mRanges.mRanges)
							ranges.Subtract(start, end);
					}
					else
						ranges.UniteWith(use.mRanges);
				}
			}
		}
		let entry = func.mFirst;
		let result = scope ConstantRangeList();
		blocks.TryGetValue(entry, let entryInfo);
		if (!hasOtherWrite || ((entryInfo != null) && entryInfo.mHasUnknown))
			Visit(entry, result);
		else
		{
			let order = GraphUtils.GetReversePostOrder(entry, .. scope .());
			for (int i = order.Count - 1; i >= 0; i--)
			{
				let ranges = new ConstantRangeList();
				Visit(order[i], ranges);
				if (ranges.IsEmpty)
					delete ranges;
				else
					initialized[order[i]] = ranges;
			}
			if (initialized.TryGetValue(entry, let ranges))
				result.Set(ranges);
		}
		if (result.IsEmpty)
			return false;
		if (let old = arg.GetAttribute(.Initializes))
		{
			let previous = scope ConstantRangeList()..Set(old);
			if (previous.Equals(result))
				return false;
			result.UniteWith(previous);
		}
		func.mAttributes.AddParam(arg.Context, arg.mIndex, result.ToAttribute());
		return true;
	}
}

/// function-attrs, for functions after those they call.
class PostOrderFunctionAttrsPass : CGSCCPass
{
	bool mSkipNonRecursive;

	public this(bool skipNonRecursive = false)
	{
		mSkipNonRecursive = skipNonRecursive;
	}

	public override PreservedAnalyses Run(CallSCC scc, AnalysisManager analyses, LazyCallGraph graph, CGSCCUpdateResult update)
	{
		let onlyArguments = mSkipNonRecursive && (scc.mNodes.Count == 1) && !scc.mNodes[0].Edges.Lookup(scc.mNodes[0]).HasValue;
		let funcs = scope SetVector<IRFunction>();
		for (let node in scc.mNodes)
		{
			if (!node.mFunc.HasOptNone && !node.mFunc.HasFnAttribute(.Naked) && !node.mFunc.HasFnAttribute(.PresplitCoroutine))
				funcs.Add(node.mFunc);
		}
		let attrs = scope FunctionAttrs(funcs, analyses);
		attrs.Run(onlyArguments);
		if (attrs.mChanged.IsEmpty)
			return .All();
		let preserved = PreservedAnalyses.CFG();
		defer delete preserved;
		for (let func in attrs.mChanged)
		{
			analyses.Invalidate(func, preserved);
			for (let use in func.Uses)
			{
				let call = use.mUser as CallBase;
				if ((call != null) && call.IsCallee(use))
					analyses.Invalidate(call.Func, preserved);
			}
		}
		return .AllFunctions(true);
	}
}

/// rpo-function-attrs: functions that are only called by ones that do not recurse do not recurse either.
class ReversePostOrderFunctionAttrsPass : ModulePass
{
	static bool HasOnlyNonRecursiveCallers(IRFunction func)
	{
		for (let use in func.Uses)
		{
			let call = use.mUser as CallBase;
			if ((call == null) || !call.IsCallee(use) || !call.Func.HasFnAttribute(.NoRecurse))
				return false;
		}
		return true;
	}

	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		let graph = analyses.GetCallGraph(module);
		graph.BuildRefSCCs();
		let work = scope List<IRFunction>();
		for (let refSCC in graph.mPostOrder)
		{
			for (let scc in refSCC.mSCCs)
			{
				let func = scc.mNodes[0].mFunc;
				if ((scc.mNodes.Count == 1) && !func.HasFnAttribute(.NoRecurse) && (func.mLinkage == .Internal))
					work.Add(func);
			}
		}
		bool changed = false;
		while (!work.IsEmpty)
		{
			let func = work.PopBack();
			if (!HasOnlyNonRecursiveCallers(func))
				continue;
			func.AddFnAttr(.NoRecurse);
			changed = true;
		}
		return changed ? PreservedAnalyses.None().Preserve<LazyCallGraph>() : .All();
	}
}

/// norecurse-lto-inference: the same with the whole program known.
class NoRecurseLTOInferencePass : ModulePass
{
	public override PreservedAnalyses Run(Module module, AnalysisManager analyses)
	{
		bool anyAddressIsTaken = false;
		for (let func in module.mFunctions)
			anyAddressIsTaken |= !func.IsDeclaration && !func.HasFnAttribute(.NoRecurse) && (!func.mLinkage.IsLocal || func.HasAddressTaken);
		let graph = analyses.GetCallGraph(module);
		graph.BuildRefSCCs();
		bool changed = false;
		for (let refSCC in graph.mPostOrder)
		{
			if ((refSCC.mSCCs.Count != 1) || (refSCC.mSCCs[0].mNodes.Count != 1))
				continue;
			let func = refSCC.mSCCs[0].mNodes[0].mFunc;
			if (!func.HasExactDefinition || func.HasFnAttribute(.NoRecurse) || FunctionAttrs.MayHaveRecursiveCallee(func, anyAddressIsTaken))
				continue;
			func.AddFnAttr(.NoRecurse);
			changed = true;
		}
		return changed ? PreservedAnalyses.None().Preserve<LazyCallGraph>() : .All();
	}
}
