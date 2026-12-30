// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Verifier.cpp: intrinsic calls
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension Verifier
{
	const uint64 cAllFPClasses = 0x3FF;

	static uint64 NumberArg(CallBase call, int index) => ((ConstantInt)call.GetOperand(index)).ZExtValue;

	/// The string passed as metadata, or null.
	static MDString StringArg(CallBase call, int index)
	{
		let argument = call.GetOperand(index) as MetadataAsValue;
		return argument?.mMetadata as MDString;
	}

	/// The called intrinsic, even if the signature of the call is wrong.
	static StringView IntrinsicOf(Value value)
	{
		let func = (value is CallBase) ? ((CallBase)value).Callee as IRFunction : null;
		return ((func != null) && func.IsIntrinsic) ? func.Name : "";
	}

	/// Whether a call is to the intrinsic itself or, for an overloaded one, to an instance of it.
	static bool IsCallTo(Value value, StringView name)
	{
		let call = value as CallBase;
		return call?.CalledFunction?.mIntrinsic?.mName == name;
	}

	static bool IsStaticAlloca(Value value)
	{
		let alloca = value as AllocaInst;
		return (alloca != null) && (alloca.GetOperand(0) is ConstantInt) && alloca.mParent.IsEntry && !alloca.mInAlloca;
	}

	/// The smallest number of elements of a vector, given what the function knows about vscale.
	static uint64 KnownElements(IRType vector, IRFunction func)
	{
		uint64 count = vector.NumElements;
		let range = func.mAttributes.mFn?.Get(.VScaleRange);
		if (range != null)
			count *= range.mInt >> 32;
		return count;
	}

	void VisitIntrinsicCall(Intrinsic intrinsic, CallBase call)
	{
		let func = call.CalledFunction;
		let type = func.FunctionType;
		let result = call.mType;
		let caller = call.Func;
		Check!(func.IsDeclaration, "Intrinsic functions should never be defined!", func);
		let overloads = scope List<IRType>();
		switch (intrinsic.CompareSignature(type, overloads))
		{
		case .WrongReturn:
			Fail("Intrinsic has incorrect return type!", func);
			return;
		case .WrongArgument:
			Fail("Intrinsic has incorrect argument type!", func);
			return;
		case .WrongVarArg:
			Fail(type.mVarArg ? "Intrinsic was not defined with variable arguments!" : "Callsite was not defined with variable arguments!", func);
			return;
		case .Match:
		}
		let expectedName = scope String();
		intrinsic.GetName(mModule, overloads, expectedName);
		if (func.Name != expectedName)
		{
			Fail(scope $"Intrinsic name not mangled correctly for type arguments! Should be: {expectedName}", func);
			return;
		}
		for (int i < call.mNumArgs)
		{
			let argument = call.GetOperand(i);
			if (let metadata = argument as MetadataAsValue)
				VisitMetadataAsValue(metadata, caller);
			Check!(!(argument is Constant) || (argument.mType.mKind != .X86AMX), "const x86_amx is not allowed in argument!");
		}

		let name = intrinsic.mName;
		switch (name)
		{
		case "llvm.assume": VisitAssume(call);
		case "llvm.ucmp", "llvm.scmp":
			let source = call.GetOperand(0).mType;
			Check!(result.ScalarType.PrimitiveSizeInBits >= 2, "result type must be at least 2 bits wide", call);
			Check!(source.IsVector == result.IsVector, "ucmp/scmp argument and result types must both be either vector or scalar types", call);
			Check!(SameShape(source, result), "return type and arguments must have the same number of elements", call);
		case "llvm.coro.id":
			let info = StripPointerCasts(call.GetOperand(3));
			if (!(info is ConstantPointerNull))
			{
				let global = info as GlobalVariable;
				Check!((global != null) && global.mIsConstant && (global.Initializer != null) && !global.IsInterposable && !global.mExternallyInitialized,
					"info argument of llvm.coro.id must refer to an initialized constant");
				Check!((global.Initializer is ConstantAggregate) || (global.Initializer is ConstantSplat),
					"info argument of llvm.coro.id must refer to either a struct or an array");
			}
		case "llvm.is.fpclass":
			Check!((NumberArg(call, 1) & ~cAllFPClasses) == 0, "unsupported bits for llvm.is.fpclass test mask");
		case "llvm.fptrunc.round":
			let mode = StringArg(call, 1);
			Check!(call.GetOperand(1) is MetadataAsValue, "missing rounding mode argument", call);
			Check!(mode != null, "invalid value for llvm.fptrunc.round metadata operand (the operand should be a string)");
			Check!(IsRoundingMode(mode.mString) && (mode.mString != "round.dynamic"), "unsupported rounding mode argument", call);
		case "llvm.experimental.memset.pattern":
			Check!(call.GetOperand(1).mType.IsSized, "unsized types cannot be used as memset patterns", call);
		case "llvm.memcpy.element.unordered.atomic", "llvm.memmove.element.unordered.atomic", "llvm.memset.element.unordered.atomic":
			let elementSize = ((ConstantInt)call.GetOperand(3)).mValue;
			Check!(elementSize.IsPowerOf2, "element size of the element-wise atomic memory intrinsic must be a power of 2", call);
			let destAlign = GetParamAttr(call, 0, .Alignment);
			Check!((destAlign != null) && (elementSize.ZExtValue <= destAlign.mInt), "incorrect alignment of the destination argument", call);
			if (!name.StartsWith("llvm.memset"))
			{
				let sourceAlign = GetParamAttr(call, 1, .Alignment);
				Check!((sourceAlign != null) && (elementSize.ZExtValue <= sourceAlign.mInt), "incorrect alignment of the source argument", call);
			}
		case "llvm.call.preallocated.setup": VisitPreallocatedSetup(call);
		case "llvm.call.preallocated.arg":
			Check!(IntrinsicOf(call.GetOperand(0)) == "llvm.call.preallocated.setup",
				"llvm.call.preallocated.arg token argument must be a llvm.call.preallocated.setup");
			Check!(call.HasFnAttr(.Preallocated), "llvm.call.preallocated.arg must be called with a \"preallocated\" call site attribute");
		case "llvm.call.preallocated.teardown":
			Check!(IntrinsicOf(call.GetOperand(0)) == "llvm.call.preallocated.setup",
				"llvm.call.preallocated.teardown token argument must be a llvm.call.preallocated.setup");
		case "llvm.gcroot", "llvm.gcwrite", "llvm.gcread":
			if (name == "llvm.gcroot")
			{
				let alloca = StripPointerCasts(call.GetOperand(0)) as AllocaInst;
				Check!(alloca != null, "llvm.gcroot parameter #1 must be an alloca.", call);
				Check!(call.GetOperand(1) is Constant, "llvm.gcroot parameter #2 must be a constant.", call);
				Check!(alloca.mAllocatedType.IsPointer || !(call.GetOperand(1) is ConstantPointerNull),
					"llvm.gcroot parameter #1 must either be a pointer alloca, or argument #2 must be a non-null constant.", call);
			}
			Check!(caller.mGC != null, "Enclosing function does not use GC.", call);
		case "llvm.init.trampoline":
			Check!(StripPointerCasts(call.GetOperand(1)) is IRFunction, "llvm.init_trampoline parameter #2 must resolve to a function.", call);
		case "llvm.prefetch":
			Check!(NumberArg(call, 1) < 2, "rw argument to llvm.prefetch must be 0-1", call);
			Check!(NumberArg(call, 2) < 4, "locality argument to llvm.prefetch must be 0-3", call);
			Check!(NumberArg(call, 3) < 2, "cache type argument to llvm.prefetch must be 0-1", call);
		case "llvm.reloc.none": Check!(StringArg(call, 0) != null, "llvm.reloc.none argument must be a metadata string", call);
		case "llvm.stackprotector":
			Check!(StripPointerCasts(call.GetOperand(1)) is AllocaInst, "llvm.stackprotector parameter #2 must resolve to an alloca.", call);
		case "llvm.localescape":
			Check!(call.mParent.IsEntry, "llvm.localescape used outside of entry block", call);
			Check!(!mSawFrameEscape, "multiple calls to llvm.localescape in one function", call);
			for (int i < call.mNumArgs)
				Check!((call.GetOperand(i) is ConstantPointerNull) || IsStaticAlloca(StripPointerCasts(call.GetOperand(i))),
					"llvm.localescape only accepts static allocas", call);
			mFrameEscapes.TryGetValue(caller, var escape);
			escape.mEscaped = call.mNumArgs;
			mFrameEscapes[caller] = escape;
			mSawFrameEscape = true;
		case "llvm.localrecover":
			let parent = StripPointerCasts(call.GetOperand(0)) as IRFunction;
			Check!((parent != null) && !parent.IsDeclaration, "llvm.localrecover first argument must be function defined in this module", call);
			mFrameEscapes.TryGetValue(parent, var recover);
			recover.mRecovered = Math.Max(recover.mRecovered, (int)((ConstantInt)call.GetOperand(2)).mValue.LimitedValue(uint32.MaxValue) + 1);
			mFrameEscapes[parent] = recover;
		case "llvm.experimental.gc.statepoint":
			Check!(caller.mGC != null, "Enclosing function does not use GC.", call);
			VerifyStatepoint(call);
		case "llvm.experimental.gc.result":
			Check!(caller.mGC != null, "Enclosing function does not use GC.", call);
			let statepoint = call.GetOperand(0);
			if (!(statepoint is UndefValue))
			{
				Check!(IsCallTo(statepoint, "llvm.experimental.gc.statepoint"), "gc.result operand #1 must be from a statepoint", call);
				let target = GetParamAttr((CallBase)statepoint, 2, .ElementType);
				Check!((target != null) && target.mType.IsFunction && (result == target.mType.ReturnType),
					"gc.result result type does not match wrapped callee", call);
			}
		case "llvm.experimental.gc.relocate": VisitRelocate(call);
		case "llvm.experimental.patchpoint":
			const uint32 cAnyReg = 13;
			Check!((call.mCallingConv != cAnyReg) || result.IsSingleValue, "patchpoint: invalid return type used with anyregcc", call);
		case "llvm.eh.exceptioncode", "llvm.eh.exceptionpointer":
			Check!(OpcodeOf(call.GetOperand(0)) == .CatchPad, "eh.exceptionpointer argument must be a catchpad", call);
		case "llvm.get.active.lane.mask":
			Check!(result.IsVector, "get_active_lane_mask: must return a vector", call);
			Check!(result.ScalarType.IsIntegerOf(1), "get_active_lane_mask: element type is not i1", call);
		case "llvm.experimental.get.vector.length":
			Check!(((ConstantInt)call.GetOperand(1)).mValue.IsStrictlyPositive, "get_vector_length: VF must be positive", call);
		case "llvm.masked.load":
			let loadMask = call.GetOperand(1).mType;
			Check!(result.IsVector, "masked_load: must return a vector", call);
			Check!(loadMask.IsVector, "masked_load: mask must be vector", call);
			Check!(call.GetOperand(2).mType == result, "masked_load: pass through and return type must match", call);
			Check!(SameShape(loadMask, result), "masked_load: vector mask must be same length as return", call);
		case "llvm.masked.store":
			Check!(call.GetOperand(2).mType.IsVector, "masked_store: mask must be vector", call);
			Check!(SameShape(call.GetOperand(2).mType, call.GetOperand(0).mType), "masked_store: vector mask must be same length as value", call);
		case "llvm.experimental.guard":
			Check!(call.mOpcode == .Call, "experimental_guard cannot be invoked", call);
			Check!(CountBundles(call, "deopt") == 1, "experimental_guard must have exactly one \"deopt\" operand bundle");
		case "llvm.experimental.deoptimize":
			Check!(call.mOpcode == .Call, "experimental_deoptimize cannot be invoked", call);
			Check!(CountBundles(call, "deopt") == 1, "experimental_deoptimize must have exactly one \"deopt\" operand bundle");
			Check!(result == caller.ReturnType, "experimental_deoptimize return type must match caller return type");
			let next = call.mNext;
			Check!((next != null) && (next.mOpcode == .Ret), "calls to experimental_deoptimize must be followed by a return");
			Check!(result.IsVoid || ((next.NumOperands == 1) && (next.GetOperand(0) == call)),
				"calls to experimental_deoptimize must be followed by a return of the value computed by experimental_deoptimize");
		case "llvm.va_start": Check!(caller.FunctionType.mVarArg, "va_start called in a non-varargs function");
		case "llvm.get.dynamic.area.offset":
			Check!(result.IsIntegerOf((.)mLayout.PointerBits(mLayout.mAllocaAddressSpace)),
				"get_dynamic_area_offset result type must be scalar integer matching alloca address space width", call);
		case "llvm.vector.reduce.and", "llvm.vector.reduce.or", "llvm.vector.reduce.xor", "llvm.vector.reduce.add", "llvm.vector.reduce.mul",
			"llvm.vector.reduce.smax", "llvm.vector.reduce.smin", "llvm.vector.reduce.umax", "llvm.vector.reduce.umin":
			let vector = call.GetOperand(0).mType;
			Check!(vector.IsIntOrIntVector && vector.IsVector, "Intrinsic has incorrect argument type!");
		case "llvm.vector.reduce.fmax", "llvm.vector.reduce.fmin", "llvm.vector.reduce.fadd", "llvm.vector.reduce.fmul":
			// The first operand of a sum or product is the start value.
			let vector = call.GetOperand((name.EndsWith("fadd") || name.EndsWith("fmul")) ? 1 : 0).mType;
			Check!(vector.IsFPOrFPVector && vector.IsVector, "Intrinsic has incorrect argument type!");
		case "llvm.smul.fix", "llvm.smul.fix.sat", "llvm.umul.fix", "llvm.umul.fix.sat", "llvm.sdiv.fix", "llvm.sdiv.fix.sat", "llvm.udiv.fix",
			"llvm.udiv.fix.sat":
			let width = call.GetOperand(0).mType.ScalarType.PrimitiveSizeInBits;
			Check!(call.GetOperand(2).mType.BitWidth <= 32, "third operand of [us][mul|div]_fix[_sat] must fit within 32 bits");
			if (name.StartsWith("llvm.s"))
				Check!(NumberArg(call, 2) < (uint64)width, "the scale of s[mul|div]_fix[_sat] must be less than the width of the operands");
			else
				Check!(NumberArg(call, 2) <= (uint64)width, "the scale of u[mul|div]_fix[_sat] must be less than or equal to the width of the operands");
		case "llvm.lrint", "llvm.llrint", "llvm.lround", "llvm.llround":
			let source = call.GetOperand(0).mType;
			StringView problem = "";
			if (!source.IsFPOrFPVector || !result.IsIntOrIntVector)
				problem = ": argument must be floating-point or vector of floating-points, and result must be integer or vector of integers";
			else if (source.IsVector != result.IsVector)
				problem = ": argument and result disagree on vector use";
			else if (!SameShape(source, result))
				problem = ": argument must be same length as result";
			if (!problem.IsEmpty)
				Fail(scope $"{expectedName}{problem}", call);
		case "llvm.bswap": Check!(result.ScalarType.PrimitiveSizeInBits % 16 == 0, "bswap must be an even number of bytes", call);
		case "llvm.invariant.start":
			let size = call.GetOperand(0) as ConstantInt;
			Check!((size != null) && (!size.mValue.IsNegative || size.mValue.IsAllOnes), "invariant_start parameter must be -1, 0 or a positive number", call);
		case "llvm.matrix.multiply", "llvm.matrix.transpose", "llvm.matrix.column.major.load", "llvm.matrix.column.major.store": VisitMatrix(name, call);
		case "llvm.vector.splice.left", "llvm.vector.splice.right":
			let index = NumberArg(call, 2);
			let count = result.IsScalableVector ? KnownElements(result, caller) : result.NumElements;
			if (name == "llvm.vector.splice.left")
				Check!(index < count, "The splice index exceeds the range [0, VL-1] where VL is the known minimum number of elements in the vector. For scalable vectors the minimum number of elements is determined from vscale_range.", call);
			else
				Check!(index <= count, "The splice index exceeds the range [0, VL] where VL is the known minimum number of elements in the vector. For scalable vectors the minimum number of elements is determined from vscale_range.", call);
		case "llvm.stepvector":
			Check!(result.IsVector && result.ScalarType.IsInteger && (result.ScalarType.BitWidth >= 8),
				"stepvector only supported for vectors of integers with a bitwidth of at least 8.", call);
		case "llvm.experimental.vector.match":
			let first = call.GetOperand(0).mType, second = call.GetOperand(1).mType, mask = call.GetOperand(2).mType;
			Check!(first.IsVector && second.IsVector && mask.IsVector, "Operands must be vectors.", call);
			Check!(!second.IsScalableVector, "Second operand must be a fixed length vector.", call);
			Check!(first.ElementType.IsInteger, "First operand must be a vector of integers.", call);
			Check!(first.ElementType == second.ElementType, "First two operands must have the same element type.", call);
			Check!(SameShape(first, mask), "First operand and mask must have the same number of elements.", call);
			Check!(mask.ElementType.IsIntegerOf(1), "Mask must be a vector of i1's.", call);
			Check!(result == mask, "Return type must match the mask type.", call);
		case "llvm.vector.insert", "llvm.vector.extract":
			let isInsert = name == "llvm.vector.insert";
			let vector = call.GetOperand(0).mType;
			let part = isInsert ? call.GetOperand(1).mType : result;
			let index = (uint64)(uint32)NumberArg(call, isInsert ? 2 : 1);
			Check!(vector.ElementType == part.ElementType, isInsert ? "vector_insert parameters must have the same element type." :
				"vector_extract result must have the same element type as the input vector.", call);
			Check!(index % (uint64)part.NumElements == 0, isInsert ?
				"vector_insert index must be a constant multiple of the subvector's known minimum vector length." :
				"vector_extract index must be a constant multiple of the result type's known minimum vector length.");
			Check!((vector.IsScalableVector != part.IsScalableVector) || (index + (uint64)part.NumElements <= (uint64)vector.NumElements), isInsert ?
				"subvector operand of vector_insert would overrun the vector being inserted into." : "vector_extract would overrun.");
		case "llvm.vector.partial.reduce.add", "llvm.vector.partial.reduce.fadd":
			Check!(call.GetOperand(1).mType.NumElements % call.GetOperand(0).mType.NumElements == 0,
				"Invalid vector widths for partial reduction. The width of the input vector must be a positive integer multiple of the width of the accumulator vector.");
		case "llvm.experimental.noalias.scope.decl": mScopeDeclarations.Add(call);
		case "llvm.preserve.array.access.index", "llvm.preserve.struct.access.index", "llvm.aarch64.ldaxr", "llvm.aarch64.ldxr", "llvm.arm.ldaex",
			"llvm.arm.ldrex":
			Check!(HasParamAttr(call, 0, .ElementType), "Intrinsic requires elementtype attribute on first argument.", call);
		case "llvm.aarch64.stlxr", "llvm.aarch64.stxr", "llvm.arm.stlex", "llvm.arm.strex":
			Check!(call.mAttributes.HasParam(1, .ElementType), "Intrinsic requires elementtype attribute on second argument.", call);
		case "llvm.aarch64.prefetch":
			Check!(NumberArg(call, 1) < 2, "write argument to llvm.aarch64.prefetch must be 0 or 1", call);
			Check!(NumberArg(call, 2) < 4, "target argument to llvm.aarch64.prefetch must be 0-3", call);
			Check!(NumberArg(call, 3) < 2, "stream argument to llvm.aarch64.prefetch must be 0 or 1", call);
			Check!(NumberArg(call, 4) < 2, "isdata argument to llvm.aarch64.prefetch must be 0 or 1", call);
		case "llvm.aarch64.range.prefetch":
			Check!(NumberArg(call, 1) < 2, "write argument to llvm.aarch64.range.prefetch must be 0 or 1", call);
			Check!(NumberArg(call, 2) < 2, "stream argument to llvm.aarch64.range.prefetch must be 0 or 1", call);
		case "llvm.callbr.landingpad":
			let callBr = call.GetOperand(0) as CallBase;
			Check!((callBr != null) && (callBr.mOpcode == .CallBr), "intrinstic requires callbr operand", call);
			let pred = GetUniquePredecessor(call.mParent);
			Check!(pred != null, "Intrinsic in block must have 1 unique predecessor", call);
			Check!(pred.Terminator.mOpcode == .CallBr, "Intrinsic must have corresponding callbr in predecessor", call);
			bool isIndirect = false;
			for (int i = 1; i < callBr.NumSuccessors; i++)
				isIndirect |= callBr.GetSuccessor(i) == call.mParent;
			Check!(isIndirect, "Intrinsic's corresponding callbr must have intrinsic's parent basic block in indirect destination list", call);
			Check!(call.mPrev == null, "No other instructions may proceed intrinsic", call);
		case "llvm.nvvm.setmaxnreg.inc.sync.aligned.u32", "llvm.nvvm.setmaxnreg.dec.sync.aligned.u32":
			Check!(NumberArg(call, 0) % 8 == 0, "reg_count argument to nvvm.setmaxnreg must be in multiples of 8");
		case "llvm.ptrmask":
			let pointer = call.GetOperand(0).mType, mask = call.GetOperand(1).mType;
			Check!(pointer.IsPtrOrPtrVector, "llvm.ptrmask intrinsic first argument must be pointer or vector of pointers", call);
			Check!(pointer.IsVector == mask.IsVector, "llvm.ptrmask intrinsic arguments must be both scalars or both vectors", call);
			Check!(SameShape(pointer, mask), "llvm.ptrmask intrinsic arguments must have the same number of elements", call);
			Check!(mLayout.IndexBits(pointer.AddressSpace) == (int)mask.ScalarType.PrimitiveSizeInBits,
				"llvm.ptrmask intrinsic second argument bitwidth must match pointer index type size of first argument", call);
		case "llvm.thread.pointer":
			Check!(result.AddressSpace == mLayout.mGlobalsAddressSpace, "llvm.thread.pointer intrinsic return type must be for the globals address space", call);
		case "llvm.threadlocal.address":
			let global = call.GetOperand(0) as GlobalValue;
			Check!(global != null, "llvm.threadlocal.address first argument must be a GlobalValue");
			Check!(IsThreadLocal(global), "llvm.threadlocal.address operand isThreadLocal() must be true");
		case "llvm.lifetime.start", "llvm.lifetime.end":
			Check!((call.GetOperand(0) is AllocaInst) || (call.GetOperand(0) is PoisonValue),
				"llvm.lifetime.start/end can only be used on alloca or poison", call);
		default:
			if (name.StartsWith("llvm.vp.") || (name == "llvm.experimental.vp.splice"))
				VisitVP(name, call);
			else if (name.StartsWith("llvm.experimental.constrained."))
				VisitConstrainedFP(name, call);
			else if (name.StartsWith("llvm.amdgcn."))
				VisitAMDGPU(name, call);
		}

		if (MayLowerToCall(func) && HasScopedPersonality(caller))
		{
			ColorFunclets(caller);
			bool isInFunclet = false;
			if (mFuncletColors.TryGetValue(call.mParent, let colors))
			{
				for (let color in colors)
					isInFunclet |= IsFuncletPad(color.FirstNonPhi);
			}
			Check!(!isInFunclet || (CountBundles(call, "funclet") > 0), "Missing funclet token on intrinsic call", call);
		}
	}

	/// Aliases are thread local if what they refer to is.
	static bool IsThreadLocal(GlobalValue global)
	{
		if (global.mThreadLocal != .None)
			return true;
		let target = (global is GlobalIndirect) ? FindBaseObject(global, scope .()) : null;
		return (target != null) && (target.mThreadLocal != .None);
	}

	/// The block before this one, even if several edges lead from there to here.
	static BasicBlock GetUniquePredecessor(BasicBlock block)
	{
		let preds = scope List<BasicBlock>();
		block.GetPredecessors(preds);
		for (let pred in preds)
		{
			if (pred != preds[0])
				return null;
		}
		return preds.IsEmpty ? null : preds[0];
	}

	void VisitAssume(CallBase call)
	{
		if ((call.mBundles == null) || call.mBundles.IsEmpty)
			return;
		let condition = call.GetOperand(0) as ConstantInt;
		Check!((condition != null) && condition.mValue.IsOne, "assume with operand bundles must have i1 true condition", call);
		for (let bundle in call.mBundles)
		{
			IRType TypeOf(int index) => call.GetOperand(bundle.mBegin + index).mType;
			let count = bundle.mCount;
			if (bundle.mTag == "separate_storage")
			{
				Check!(count == 2, "separate_storage assumptions should have 2 arguments", call);
				Check!(TypeOf(0).IsPointer && TypeOf(1).IsPointer, "arguments to separate_storage assumptions should be pointers", call);
				continue;
			}
			var kind = AttrKind.String;
			Check!((bundle.mTag == "ignore") || AttrKind.FromName(bundle.mTag, out kind), "tags must be valid attribute names", call);
			if ((kind == .Alignment) || (kind == .Dereferenceable))
			{
				if (kind == .Alignment)
					Check!((count == 2) || (count == 3), "alignment assumptions should have 2 or 3 arguments", call);
				else
					Check!(count == 2, "dereferenceable assumptions should have 2 arguments", call);
				Check!(TypeOf(0).IsPointer, "first argument should be a pointer", call);
				Check!(TypeOf(1).IsInteger, "second argument should be an integer", call);
				Check!((count == 2) || TypeOf(2).IsInteger, "third argument should be an integer if present", call);
				continue;
			}
			Check!(count <= 2, "too many arguments", call);
			if (kind == .String)
				break;
			if (!kind.IsFlag && !kind.IsTypeAttr && (kind != .Range) && (kind != .Initializes))
			{
				Check!(count == 2, "this attribute should have 2 arguments", call);
				Check!(call.GetOperand(bundle.mBegin + 1) is ConstantInt, "the second argument should be a constant integral value", call);
			}
			else if (kind.AppliesToParam)
				Check!(count == 1, "this attribute should have one argument", call);
			else if (kind.AppliesToFunction)
				Check!(count == 0, "this attribute has no argument", call);
		}
	}

	void VisitPreallocatedSetup(CallBase call)
	{
		let count = ((ConstantInt)call.GetOperand(0)).mValue;
		bool foundCall = false;
		for (let use in call.Uses)
		{
			let user = use.mUser as CallBase;
			Check!(user != null, "Uses of llvm.call.preallocated.setup must be calls");
			switch (IntrinsicOf(user))
			{
			case "llvm.call.preallocated.arg":
				let index = user.GetOperand(1) as ConstantInt;
				Check!(index != null, "llvm.call.preallocated.alloc arg index must be a constant");
				Check!(!index.mValue.IsNegative && index.mValue.SLt(count),
					"llvm.call.preallocated.alloc arg index must be between 0 and corresponding llvm.call.preallocated.setup's argument count");
			case "llvm.call.preallocated.teardown":
			default:
				Check!(!foundCall, "Can have at most one call corresponding to a llvm.call.preallocated.setup");
				foundCall = true;
				uint64 preallocated = 0;
				for (int i < user.mNumArgs)
					preallocated += HasParamAttr(user, i, .Preallocated) ? 1 : 0;
				Check!(preallocated != 0, "cannot use preallocated intrinsics on a call without preallocated arguments");
				Check!(count.LimitedValue() == preallocated,
					"llvm.call.preallocated.setup arg size must be equal to number of preallocated arguments at call site", call);
				let bundles = CountBundles(user, "preallocated");
				if (bundles > 1)
					return;
				Check!(bundles == 1, "Use of llvm.call.preallocated.setup outside intrinsics must be in \"preallocated\" operand bundle");
				Check!(GetBundleInput(user, "preallocated") == call,
					"preallocated bundle must have token from corresponding llvm.call.preallocated.setup");
			}
		}
	}

	// Garbage collection

	void VerifyStatepoint(CallBase call)
	{
		let effects = call.MemoryEffects;
		Check!((effects != 0) && ((effects & IRAttribute.UniformMemory(2)) != 0) && ((effects & ~(uint64)3) != 0),
			"gc.statepoint must read and write all memory to preserve reordering restrictions required by safepoint semantics", call);
		Check!(((ConstantInt)call.GetOperand(1)).SExtValue >= 0, "gc.statepoint number of patchable bytes must be positive", call);
		let elementType = GetParamAttr(call, 2, .ElementType);
		Check!(elementType != null, "gc.statepoint callee argument must have elementtype attribute", call);
		let target = elementType.mType;
		Check!(target.IsFunction, "gc.statepoint callee elementtype must be function type", call);
		let count = (int)(int32)NumberArg(call, 3);
		Check!(count >= 0, "gc.statepoint number of arguments to underlying call must be positive", call);
		if (target.mVarArg)
		{
			Check!(count >= target.NumParams, "gc.statepoint mismatch in number of vararg call args", call);
			Check!(target.ReturnType.IsVoid, "gc.statepoint doesn't support wrapping non-void vararg functions yet", call);
		}
		else
			Check!(count == target.NumParams, "gc.statepoint mismatch in number of call args", call);
		const uint64 cAllFlags = 3;
		Check!((NumberArg(call, 4) & ~cAllFlags) == 0, "unknown flag used in gc.statepoint flags argument", call);
		// The arguments are followed by the numbers of transition and deoptimization arguments, which now go into bundles.
		Check!(call.mNumArgs >= 7 + count, "gc.statepoint too few arguments", call);
		for (int i < target.NumParams)
		{
			Check!(call.GetOperand(5 + i).mType == target.GetParam(i), "gc.statepoint call argument does not match wrapped function type", call);
			Check!(!target.mVarArg || !call.mAttributes.HasParam(5 + i, .StructRet), "Attribute 'sret' cannot be used for vararg call arguments!", call);
		}
		let transitions = call.GetOperand(5 + count) as ConstantInt;
		Check!(transitions != null, "gc.statepoint number of transition arguments must be constant integer", call);
		Check!(transitions.mValue.IsZero, "gc.statepoint w/inline transition bundle is deprecated", call);
		let deopts = call.GetOperand(6 + count) as ConstantInt;
		Check!(deopts != null, "gc.statepoint number of deoptimization arguments must be constant integer", call);
		Check!(deopts.mValue.IsZero, "gc.statepoint w/inline deopt operands is deprecated", call);
		Check!(call.mNumArgs == 7 + count, "gc.statepoint too many arguments", call);
		for (let use in call.Uses)
		{
			let user = use.mUser as CallBase;
			Check!((user != null) && (user.mOpcode == .Call), "illegal use of statepoint token", call);
			let isResult = IsCallTo(user, "llvm.experimental.gc.result");
			Check!(isResult || IsCallTo(user, "llvm.experimental.gc.relocate"), "gc.result or gc.relocate are the only value uses of a gc.statepoint", call);
			Check!(!isResult || (user.GetOperand(0) == call), "gc.result connected to wrong gc.statepoint", call);
		}
	}

	void VisitRelocate(CallBase call)
	{
		let result = call.mType;
		Check!(call.mNumArgs == 3, "wrong number of arguments", call);
		Check!(result.IsPtrOrPtrVector, "gc.relocate must return a pointer or a vector of pointers", call);
		var statepoint = call.GetOperand(0);
		if (let pad = statepoint as LandingPadInst)
		{
			let invokeBlock = GetUniquePredecessor(pad.mParent);
			Check!(invokeBlock != null, "safepoints should have unique landingpads", pad.mParent);
			Check!(IsCallTo(invokeBlock.Terminator, "llvm.experimental.gc.statepoint"), "gc relocate should be linked to a statepoint", invokeBlock);
			statepoint = invokeBlock.Terminator;
		}
		else
			Check!(IsCallTo(statepoint, "llvm.experimental.gc.statepoint") || (statepoint is UndefValue),
				"gc relocate is incorrectly tied to the statepoint", call);
		Check!(call.GetOperand(1) is ConstantInt, "gc.relocate operand #2 must be integer offset", call);
		Check!(call.GetOperand(2) is ConstantInt, "gc.relocate operand #3 must be integer offset", call);
		if (statepoint is UndefValue)
			return;
		let baseIndex = NumberArg(call, 1), derivedIndex = NumberArg(call, 2);
		// Without a bundle the indices refer to the arguments of the statepoint.
		let point = (CallBase)statepoint;
		int begin = 0;
		if (CountBundles(point, "gc-live") > 0)
		{
			for (let bundle in point.mBundles)
			{
				if (bundle.mTag != "gc-live")
					continue;
				Check!(baseIndex < (uint64)bundle.mCount, "gc.relocate: statepoint base index out of bounds", call);
				Check!(derivedIndex < (uint64)bundle.mCount, "gc.relocate: statepoint derived index out of bounds", call);
				begin = bundle.mBegin;
				break;
			}
		}
		let baseType = point.GetOperand(begin + (int)baseIndex).mType;
		let derivedType = point.GetOperand(begin + (int)derivedIndex).mType;
		Check!(baseType.IsPtrOrPtrVector && derivedType.IsPtrOrPtrVector, "gc.relocate: relocated value must be a pointer", call);
		Check!(result.IsVector == derivedType.IsVector, "gc.relocate: vector relocates to vector and pointer to pointer", call);
		Check!(result.AddressSpace == derivedType.AddressSpace, "gc.relocate: relocating a pointer shouldn't change its address space", call);
		let collector = call.Func.mGC;
		Check!((collector != null) && IsOneOf(collector, "statepoint-example", "coreclr", "erlang", "ocaml", "shadow-stack"),
			"gc.relocate: calling function must have GCStrategy", call.Func);
		// Only these two keep their objects in an address space of their own.
		if ((collector == "statepoint-example") || (collector == "coreclr"))
		{
			Check!(result.AddressSpace == 1, "gc.relocate: must return gc pointer", call);
			Check!(baseType.AddressSpace == 1, "gc.relocate: relocated value must be a gc pointer", call);
			Check!(derivedType.AddressSpace == 1, "gc.relocate: relocated value must be a gc pointer", call);
		}
	}

	// Vectors and floating point

	void VisitMatrix(StringView name, CallBase call)
	{
		let func = call.CalledFunction;
		uint64 rows, columns;
		var result = call.mType;
		IRType firstElement = null, secondElement = null;
		ConstantInt stride = null;
		switch (name)
		{
		case "llvm.matrix.multiply":
			let first = call.GetOperand(0).mType, second = call.GetOperand(1).mType;
			rows = NumberArg(call, 2);
			let inner = NumberArg(call, 3);
			columns = NumberArg(call, 4);
			Check!((uint64)first.NumElements == rows * inner, "First argument of a matrix operation does not match specified shape!");
			Check!((uint64)second.NumElements == inner * columns, "Second argument of a matrix operation does not match specified shape!");
			firstElement = first.ElementType;
			secondElement = second.ElementType;
		case "llvm.matrix.transpose":
			rows = NumberArg(call, 1);
			columns = NumberArg(call, 2);
			firstElement = call.GetOperand(0).mType.ElementType;
		case "llvm.matrix.column.major.load":
			stride = call.GetOperand(1) as ConstantInt;
			rows = NumberArg(call, 3);
			columns = NumberArg(call, 4);
		default:
			stride = call.GetOperand(2) as ConstantInt;
			rows = NumberArg(call, 4);
			columns = NumberArg(call, 5);
			result = call.GetOperand(0).mType;
			firstElement = result.ElementType;
		}
		let element = result.ElementType;
		Check!(element.IsInteger || element.IsFloatingPoint, "Result type must be an integer or floating-point type!", func);
		Check!((firstElement == null) || (element == firstElement), "Vector element type mismatch of the result and first operand vector!", func);
		Check!((secondElement == null) || (element == secondElement), "Vector element type mismatch of the result and second operand vector!", func);
		Check!((uint64)result.NumElements == rows * columns, "Result of a matrix operation does not fit in the returned vector!");
		if (stride != null)
		{
			Check!(stride.mType.BitWidth <= 64, "Stride bitwidth cannot exceed 64!", func);
			Check!(stride.ZExtValue >= rows, "Stride must be greater or equal than the number of rows!", func);
		}
	}

	void VisitVP(StringView name, CallBase call)
	{
		let result = call.mType;
		let source = call.GetOperand(0).mType;
		StringView typeProblem = "", sizeProblem = "";
		bool validTypes = true, validSize = true;
		let resultBits = result.ScalarType.PrimitiveSizeInBits, sourceBits = source.ScalarType.PrimitiveSizeInBits;
		switch (name)
		{
		case "llvm.vp.trunc":
			validTypes = result.IsIntOrIntVector && source.IsIntOrIntVector;
			typeProblem = "llvm.vp.trunc intrinsic first argument and result element type must be integer";
			validSize = resultBits < sourceBits;
			sizeProblem = "llvm.vp.trunc intrinsic the bit size of first argument must be larger than the bit size of the return type";
		case "llvm.vp.zext", "llvm.vp.sext":
			validTypes = result.IsIntOrIntVector && source.IsIntOrIntVector;
			typeProblem = "llvm.vp.zext or llvm.vp.sext intrinsic first argument and result element type must be integer";
			validSize = resultBits > sourceBits;
			sizeProblem = "llvm.vp.zext or llvm.vp.sext intrinsic the bit size of first argument must be smaller than the bit size of the return type";
		case "llvm.vp.fptoui", "llvm.vp.fptosi", "llvm.vp.lrint", "llvm.vp.llrint":
			validTypes = result.IsIntOrIntVector && source.IsFPOrFPVector;
			typeProblem = "llvm.vp.fptoui, llvm.vp.fptosi, llvm.vp.lrint or llvm.vp.llrintintrinsic first argument element type must be floating-point and result element type must be integer";
		case "llvm.vp.uitofp", "llvm.vp.sitofp":
			validTypes = result.IsFPOrFPVector && source.IsIntOrIntVector;
			typeProblem = "llvm.vp.uitofp or llvm.vp.sitofp intrinsic first argument element type must be integer and result element type must be floating-point";
		case "llvm.vp.fptrunc":
			validTypes = result.IsFPOrFPVector && source.IsFPOrFPVector;
			typeProblem = "llvm.vp.fptrunc intrinsic first argument and result element type must be floating-point";
			validSize = resultBits < sourceBits;
			sizeProblem = "llvm.vp.fptrunc intrinsic the bit size of first argument must be larger than the bit size of the return type";
		case "llvm.vp.fpext":
			validTypes = result.IsFPOrFPVector && source.IsFPOrFPVector;
			typeProblem = "llvm.vp.fpext intrinsic first argument and result element type must be floating-point";
			validSize = resultBits > sourceBits;
			sizeProblem = "llvm.vp.fpext intrinsic the bit size of first argument must be smaller than the bit size of the return type";
		case "llvm.vp.ptrtoint":
			validTypes = result.IsIntOrIntVector && source.IsPtrOrPtrVector;
			typeProblem = "llvm.vp.ptrtoint intrinsic first argument element type must be pointer and result element type must be integer";
		case "llvm.vp.inttoptr":
			validTypes = result.IsPtrOrPtrVector && source.IsIntOrIntVector;
			typeProblem = "llvm.vp.inttoptr intrinsic first argument element type must be integer and result element type must be pointer";
		case "llvm.vp.fcmp":
			let predicate = StringArg(call, 2);
			Check!((predicate != null) && IsFloatPredicate(predicate.mString), "invalid predicate for VP FP comparison intrinsic", call);
		case "llvm.vp.icmp":
			let predicate = StringArg(call, 2);
			Check!((predicate != null) && IsOneOf(predicate.mString, "eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"),
				"invalid predicate for VP integer comparison intrinsic", call);
		case "llvm.vp.is.fpclass":
			Check!((NumberArg(call, 1) & ~cAllFPClasses) == 0, "unsupported bits for llvm.vp.is.fpclass test mask");
		case "llvm.experimental.vp.splice":
			let index = ((ConstantInt)call.GetOperand(2)).SExtValue;
			let count = (int64)KnownElements(result, call.Func);
			Check!((index >= -count) && (index < count),
				"The splice index exceeds the range [-VL, VL-1] where VL is the known minimum number of elements in the vector. For scalable vectors the minimum number of elements is determined from vscale_range.", call);
		default:
		}
		if (typeProblem.IsEmpty)
			return;
		Check!(SameShape(source, result), "VP cast intrinsic first argument and result vector lengths must be equal", call);
		Check!(validTypes, typeProblem, call);
		Check!(validSize, sizeProblem, call);
	}

	static bool IsFloatPredicate(StringView text) =>
		IsOneOf(text, "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge", "ult", "ule", "une");

	static bool IsRoundingMode(StringView text) =>
		IsOneOf(text, "round.dynamic", "round.tonearest", "round.tonearestaway", "round.downward", "round.upward", "round.towardzero");

	void VisitConstrainedFP(StringView name, CallBase call)
	{
		let result = call.mType;
		let source = call.GetOperand(0).mType;
		bool hasRounding = true;
		switch (name.Substring("llvm.experimental.constrained.".Length))
		{
		case "lrint", "llrint": Check!(!source.IsVector && !result.IsVector, "Intrinsic does not support vectors", call);
		case "lround", "llround":
			hasRounding = false;
			Check!(!source.IsVector && !result.IsVector, "Intrinsic does not support vectors", call);
		case "fcmp", "fcmps":
			hasRounding = false;
			let predicate = StringArg(call, 2);
			Check!((predicate != null) && IsFloatPredicate(predicate.mString), "invalid predicate for constrained FP comparison intrinsic", call);
		case "fptosi", "fptoui":
			hasRounding = false;
			Check!(source.IsFPOrFPVector, "Intrinsic first argument must be floating point", call);
			Check!(source.IsVector == result.IsVector, "Intrinsic first argument and result disagree on vector use", call);
			Check!(result.IsIntOrIntVector, "Intrinsic result must be an integer", call);
			Check!(SameShape(source, result), "Intrinsic first argument and result vector lengths must be equal", call);
		case "sitofp", "uitofp":
			Check!(source.IsIntOrIntVector, "Intrinsic first argument must be integer", call);
			Check!(source.IsVector == result.IsVector, "Intrinsic first argument and result disagree on vector use", call);
			Check!(result.IsFPOrFPVector, "Intrinsic result must be a floating point", call);
			Check!(SameShape(source, result), "Intrinsic first argument and result vector lengths must be equal", call);
		case "fptrunc", "fpext":
			hasRounding = name.EndsWith("fptrunc");
			Check!(source.IsFPOrFPVector, "Intrinsic first argument must be FP or FP vector", call);
			Check!(result.IsFPOrFPVector, "Intrinsic result must be FP or FP vector", call);
			Check!(source.IsVector == result.IsVector, "Intrinsic first argument and result disagree on vector use", call);
			Check!(SameShape(source, result), "Intrinsic first argument and result vector lengths must be equal", call);
			let sourceBits = source.ScalarType.PrimitiveSizeInBits, resultBits = result.ScalarType.PrimitiveSizeInBits;
			if (hasRounding)
				Check!(sourceBits > resultBits, "Intrinsic first argument's type must be larger than result type", call);
			else
				Check!(sourceBits < resultBits, "Intrinsic first argument's type must be smaller than result type", call);
		case "ceil", "floor", "round", "roundeven", "trunc", "maxnum", "minnum", "maximum", "minimum": hasRounding = false;
		default:
		}
		let exceptions = StringArg(call, call.mNumArgs - 1);
		Check!((exceptions != null) && IsOneOf(exceptions.mString, "fpexcept.ignore", "fpexcept.maytrap", "fpexcept.strict"),
			"invalid exception behavior argument", call);
		if (hasRounding)
		{
			let rounding = StringArg(call, call.mNumArgs - 2);
			Check!((rounding != null) && IsRoundingMode(rounding.mString), "invalid rounding mode argument", call);
		}
	}

	// AMDGPU

	static bool HasInReg(Value value)
	{
		let argument = value as Argument;
		return (argument != null) && argument.mFunc.mAttributes.HasParam(argument.mIndex, .InReg);
	}

	/// The registers that the matrix formats FP32/FP8, FP6 and FP4 take, in quarters of the largest size.
	static int FormatRegisters(uint64 format, int largest) => (format < 2) ? largest : (format < 4) ? largest * 3 / 4 : largest / 2;

	static bool IsMatrixOperand(IRType type, uint64 largest) => (type.mKind == .FixedVector) && type.ElementType.IsIntegerOf(32) &&
		((type.NumElements == largest) || (type.NumElements == largest * 3 / 4) || (type.NumElements == largest / 2));

	void VisitAMDGPU(StringView name, CallBase call)
	{
		let convention = call.Func.mCallingConv;
		switch (name)
		{
		case "llvm.amdgcn.cs.chain":
			// amdgpu_{cs,cs_chain,cs_chain_preserve,es,gs,hs,ls,vs}
			switch (convention)
			{
			case 90, 104, 105, 96, 88, 93, 95, 87:
			default: Fail("Intrinsic cannot be called from functions with this calling convention", call);
			}
			Check!(HasParamAttr(call, 2, .InReg), "SGPR arguments must have the `inreg` attribute", call);
			Check!(!HasParamAttr(call, 3, .InReg), "VGPR arguments must not have the `inreg` attribute", call);
			let next = call.mNext;
			Check!((next != null) && ((next.mOpcode == .Unreachable) || IsCallTo(next, "llvm.amdgcn.unreachable")),
				"llvm.amdgcn.cs.chain must be followed by unreachable", call);
		case "llvm.amdgcn.init.exec.from.input":
			Check!(HasInReg(call.GetOperand(0)), "only inreg arguments to the parent function are valid as inputs to this intrinsic", call);
		case "llvm.amdgcn.set.inactive.chain.arg":
			if ((convention != 104) && (convention != 105))
				Fail("Intrinsic can only be used from functions with the amdgpu_cs_chain or amdgpu_cs_chain_preserve calling conventions", call);
			Check!(!HasParamAttr(call, 1, .InReg), "Value for inactive lanes must not have the `inreg` attribute", call);
			Check!(call.GetOperand(1) is Argument, "Value for inactive lanes must be a function argument", call);
			Check!(!HasInReg(call.GetOperand(1)), "Value for inactive lanes must be a VGPR function argument", call);
		case "llvm.amdgcn.call.whole.wave":
			let callee = call.GetOperand(0) as IRFunction;
			Check!(callee != null, "Indirect whole wave calls are not allowed", call);
			Check!(callee.mCallingConv == 124, "Callee must have the amdgpu_gfx_whole_wave calling convention", call);
			Check!(!callee.FunctionType.mVarArg, "Variadic whole wave calls are not allowed", call);
			Check!(call.mNumArgs == callee.mArgs.Count, "Call argument count must match callee argument count", call);
			Check!(callee.mArgs[0].mType.IsIntegerOf(1), "Callee must have i1 as its first argument", call);
			for (int i = 1; i < call.mNumArgs; i++)
			{
				Check!(call.GetOperand(i).mType == callee.mArgs[i].mType, "Argument types must match", call);
				Check!(HasParamAttr(call, i, .InReg) == HasInReg(callee.mArgs[i]), "Argument inreg attributes must match", call);
			}
		case "llvm.amdgcn.s.prefetch.data":
			// Flat, global, constant, buffer fat pointer and 32-bit constant memory
			switch (call.GetOperand(0).mType.AddressSpace)
			{
			case 0, 1, 4, 6:
			default: Check!(call.GetOperand(0).mType.AddressSpace > 9, "llvm.amdgcn.s.prefetch.data only supports global or constant memory");
			}
		case "llvm.amdgcn.mfma.scale.f32.16x16x128.f8f6f4", "llvm.amdgcn.mfma.scale.f32.32x32x64.f8f6f4":
			let first = call.GetOperand(0).mType, second = call.GetOperand(1).mType;
			let firstFormat = NumberArg(call, 3), secondFormat = NumberArg(call, 4);
			Check!(firstFormat <= 4, "invalid value for cbsz format", call);
			Check!(secondFormat <= 4, "invalid value for blgp format", call);
			Check!(IsMatrixOperand(first, 8), "operand 0 must be 4, 6 or 8 element i32 vector", call);
			Check!(IsMatrixOperand(second, 8), "operand 1 must be 4, 6 or 8 element i32 vector", call);
			Check!((int)first.NumElements >= FormatRegisters(firstFormat, 8), "invalid vector type for format", call);
			Check!((int)second.NumElements >= FormatRegisters(secondFormat, 8), "invalid vector type for format", call);
		case "llvm.amdgcn.wmma.f32.16x16x128.f8f6f4", "llvm.amdgcn.wmma.scale.f32.16x16x128.f8f6f4", "llvm.amdgcn.wmma.scale16.f32.16x16x128.f8f6f4":
			let first = call.GetOperand(1).mType, second = call.GetOperand(3).mType;
			let firstFormat = NumberArg(call, 0), secondFormat = NumberArg(call, 2);
			Check!((firstFormat <= 4) && (secondFormat <= 4), "invalid value for matrix format", call);
			Check!(IsMatrixOperand(first, 16), "operand 1 must be 8, 12 or 16 element i32 vector", call);
			Check!(IsMatrixOperand(second, 16), "operand 3 must be 8, 12 or 16 element i32 vector", call);
			Check!((int)first.NumElements >= FormatRegisters(firstFormat, 16), "invalid vector type for format", call);
			Check!((int)second.NumElements >= FormatRegisters(secondFormat, 16), "invalid vector type for format", call);
		case "llvm.amdgcn.cooperative.atomic.load.32x4B", "llvm.amdgcn.cooperative.atomic.load.16x8B", "llvm.amdgcn.cooperative.atomic.load.8x16B",
			"llvm.amdgcn.cooperative.atomic.store.32x4B", "llvm.amdgcn.cooperative.atomic.store.16x8B", "llvm.amdgcn.cooperative.atomic.store.8x16B":
			Check!(call.GetOperand(0).mType.AddressSpace <= 1, "cooperative atomic intrinsics require a generic or global pointer", call);
			let node = ((MetadataAsValue)call.GetOperand(call.mNumArgs - 1)).mMetadata as MDNode;
			Check!((node != null) && (node.mOperands.Count == 1) && (node.mOperands[0] is MDString),
				"cooperative atomic intrinsics require that the last argument is a metadata string", call);
		default:
		}
	}
}
