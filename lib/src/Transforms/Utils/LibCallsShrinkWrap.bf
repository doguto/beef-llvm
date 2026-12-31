// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LibCallsShrinkWrap.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// libcalls-shrinkwrap: makes calls of library functions whose result is not used only for arguments that set errno.
class LibCallsShrinkWrapPass : FunctionPass
{
	static Value CreateCondition(FoldingBuilder builder, Value value, CmpPredicate predicate, float limit)
	{
		let constant = ConstantFP.Get(value.mType, (double)limit);
		if (!builder.mBefore.Func.HasFnAttribute(.StrictFP))
			return builder.Compare(predicate, value, constant);
		let context = builder.mContext;
		let call = builder.CallIntrinsic("llvm.experimental.constrained.fcmp", scope IRType[](value.mType),
			scope Value[](value, constant, context.GetMetadataValue(context.GetMDString(predicate.Name)),
			context.GetMetadataValue(context.GetMDString("fpexcept.strict"))));
		call.AddFnAttr(.StrictFP);
		return call;
	}

	static Value CreateOr(CallBase call, Value a, CmpPredicate predicateA, float limitA, Value b, CmpPredicate predicateB, float limitB)
	{
		let builder = scope FoldingBuilder(call);
		let second = CreateCondition(builder, b, predicateB, limitB);
		let first = CreateCondition(builder, a, predicateA, limitA);
		return builder.Binary(.Or, first, second);
	}

	/// When pow gives an error.
	static Value GetPowCondition(CallBase call)
	{
		let power = call.GetOperand(1);
		if (let constant = call.GetOperand(0) as ConstantFP)
		{
			let number = constant.mValue.ToDouble();
			if ((number < 1.0) || (number > 255.0))
				return null;
			return CreateCondition(scope FoldingBuilder(call), power, .OGT, 127.0f);
		}
		// Integers have a known range.
		let number = call.GetOperand(0) as Instruction;
		if ((number == null) || ((number.mOpcode != .UIToFP) && (number.mOpcode != .SIToFP)))
			return null;
		float limit;
		switch (number.GetOperand(0).mType.PrimitiveSizeInBits)
		{
		case 8: limit = 128.0f;
		case 16: limit = 64.0f;
		case 32: limit = 32.0f;
		default: return null;
		}
		return CreateOr(call, number, .OLE, 0.0f, power, .OGT, limit);
	}

	static Value GetCondition(CallBase call, LibFunc func)
	{
		let value = call.GetOperand(0);
		Value Below(CmpPredicate predicate, float limit) => CreateCondition(scope FoldingBuilder(call), value, predicate, limit);
		Value Outside(float low, float high) => CreateOr(call, value, .OGT, high, value, .OLT, low);
		switch (func)
		{
		// Outside of the domain
		case .Acos, .Acosf, .Acosl, .Asin, .Asinf, .Asinl: return CreateOr(call, value, .OLT, -1.0f, value, .OGT, 1.0f);
		case .Cos, .Cosf, .Cosl, .Sin, .Sinf, .Sinl: return CreateOr(call, value, .OEQ, float.PositiveInfinity, value, .OEQ, float.NegativeInfinity);
		case .Acosh, .Acoshf, .Acoshl: return Below(.OLT, 1.0f);
		case .Sqrt, .Sqrtf, .Sqrtl: return Below(.OLT, 0.0f);
		// Too large or small
		case .Cosh, .Sinh: return Outside(-710.0f, 710.0f);
		case .Coshf, .Sinhf: return Outside(-89.0f, 89.0f);
		case .Coshl, .Sinhl: return Outside(-11357.0f, 11357.0f);
		case .Exp: return Outside(-745.0f, 709.0f);
		case .Expf: return Outside(-103.0f, 88.0f);
		case .Expl: return Outside(-11399.0f, 11356.0f);
		case .Exp10: return Outside(-323.0f, 308.0f);
		case .Exp10f: return Outside(-45.0f, 38.0f);
		case .Exp10l: return Outside(-4950.0f, 4932.0f);
		case .Exp2: return Outside(-1074.0f, 1023.0f);
		case .Exp2f: return Outside(-149.0f, 127.0f);
		case .Exp2l: return Outside(-16445.0f, 11383.0f);
		case .Expm1: return Below(.OGT, 709.0f);
		case .Expm1f: return Below(.OGT, 88.0f);
		case .Expm1l: return Below(.OGT, 11356.0f);
		// Both
		case .Atanh, .Atanhf, .Atanhl: return CreateOr(call, value, .OLE, -1.0f, value, .OGE, 1.0f);
		case .Log, .Logf, .Logl, .Log10, .Log10f, .Log10l, .Log2, .Log2f, .Log2l, .Logb, .Logbf, .Logbl: return Below(.OLE, 0.0f);
		case .Log1p, .Log1pf, .Log1pl: return Below(.OLE, -1.0f);
		case .Pow: return GetPowCondition(call);
		default: return null;
		}
	}

	static void Wrap(CallBase call, Value condition)
	{
		let func = call.Func;
		let weights = ProfData.CreateBranchWeights(call.Context, scope uint64[](1, (1 << 20) - 1));
		BasicBlockUtils.SplitBlockAndInsertIfThenElse(condition, call, false, weights, let block, ?);
		func.mSymbols.SetName(block, "cdce.call");
		func.mSymbols.SetName(block.SingleSuccessor, "cdce.end");
		call.MoveTo(block, block.mFirst, false, true);
	}

	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		if (func.HasOptSize)
			return .All();
		let library = analyses.Get<TargetLibraryInfo>(func);
		let work = scope List<(CallBase mCall, LibFunc mFunc)>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				let call = inst as CallBase;
				if ((inst.mOpcode != .Call) || call.IsNoBuiltin || call.HasUses || (call.CalledFunction == null) || (call.mNumArgs == 0))
					continue;
				if (!library.GetLibFunc(call.CalledFunction, let known) || !library.Has(known))
					continue;
				let kind = call.GetOperand(0).mType.mKind;
				if ((kind == .Float) || (kind == .Double) || (kind == .X86FP80))
					work.Add((call, known));
			}
		}
		bool changed = false;
		for (let (call, known) in work)
		{
			let condition = GetCondition(call, known);
			if (condition == null)
				continue;
			Wrap(call, condition);
			changed = true;
		}
		return changed ? .None() : .All();
	}
}
