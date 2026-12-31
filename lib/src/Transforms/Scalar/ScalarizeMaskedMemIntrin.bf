// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Scalar/ScalarizeMaskedMemIntrin.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Transforms.Scalar;

/// Replaces masked memory intrinsics that the target has no instructions for by chains of blocks which access one element each.
class ScalarizeMaskedMemIntrinPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses) =>
		Run(func, analyses.Get<TargetTransformInfo>(func)) ? PreservedAnalyses.None() : PreservedAnalyses.All();

	public static bool Run(IRFunction func, TargetTransformInfo info)
	{
		bool changed = false;
		Restart:
		while (true)
		{
			for (var block = func.mFirst; block != null; block = block.mNext)
			{
				Instruction next;
				for (var inst = block.mFirst; inst != null; inst = next)
				{
					next = inst.mNext;
					let call = inst as CallBase;
					if ((call == null) || (call.mOpcode != .Call) || (call.IntrinsicID == .None) || !IsWanted(call, info))
						continue;
					changed = true;
					if (scope MaskedAccess(call).Scalarize())
						continue Restart;
				}
			}
			return changed;
		}
	}

	static bool IsWanted(CallBase call, TargetTransformInfo info)
	{
		// The scalarization code below does not work for scalable vectors.
		if (call.mType.IsScalableVector)
			return false;
		for (int i < call.mNumArgs)
		{
			if (call.GetOperand(i).mType.IsScalableVector)
				return false;
		}
		switch (call.IntrinsicID)
		{
		case .ExperimentalVectorHistogramAdd, .ExperimentalVectorHistogramUaddSat, .ExperimentalVectorHistogramUmin, .ExperimentalVectorHistogramUmax:
			return !info.IsLegalMaskedVectorHistogram(call.GetOperand(0).mType, call.GetOperand(1).mType);
		case .MaskedLoad: return !info.IsLegalMaskedLoad(call.mType, call.GetParamAlign(0));
		case .MaskedStore: return !info.IsLegalMaskedStore(call.GetOperand(0).mType, call.GetParamAlign(1));
		case .MaskedGather:
			let align = call.GetParamAlign(0);
			return !info.IsLegalMaskedGather(call.mType, align) || info.ForceScalarizeMaskedGather(call.mType, align);
		case .MaskedScatter:
			let align = call.GetParamAlign(1);
			let type = call.GetOperand(0).mType;
			return !info.IsLegalMaskedScatter(type, align) || info.ForceScalarizeMaskedScatter(type, align);
		case .MaskedExpandload: return !info.IsLegalMaskedExpandLoad(call.mType, call.GetParamAlign(0));
		case .MaskedCompressstore: return !info.IsLegalMaskedCompressStore(call.GetOperand(0).mType, call.GetParamAlign(1));
		default: return false;
		}
	}

	/// One intrinsic that is being replaced.
	class MaskedAccess
	{
		CallBase mCall;
		FoldingBuilder mBuilder ~ delete _;
		Value mMask;
		/// The mask as an integer, or null for a single element.
		Value mScalarMask;
		int mWidth;
		IRType mElementType;
		/// In front of the conditional access, the block with that access, and the one behind it.
		BasicBlock mBefore, mInside, mAfter;

		public this(CallBase call)
		{
			mCall = call;
			mBuilder = new .(call);
		}

		/// Returns whether there are new blocks.
		public bool Scalarize()
		{
			switch (mCall.IntrinsicID)
			{
			case .MaskedLoad: return ScalarizeMaskedLoad();
			case .MaskedStore: return ScalarizeMaskedStore();
			case .MaskedGather: return ScalarizeMaskedGather();
			case .MaskedScatter: return ScalarizeMaskedScatter();
			case .MaskedExpandload: return ScalarizeMaskedExpandLoad();
			case .MaskedCompressstore: return ScalarizeMaskedCompressStore();
			default: return ScalarizeMaskedVectorHistogram();
			}
		}

		void SetTypes(IRType vectorType, Value mask)
		{
			mWidth = (.)vectorType.NumElements;
			mElementType = vectorType.ElementType;
			mMask = mask;
			mAfter = mCall.mParent;
		}

		static bool IsConstantIntVector(Value mask)
		{
			let constant = mask as Constant;
			if (constant == null)
				return false;
			for (int i < (int)mask.mType.NumElements)
			{
				if (!(constant.GetAggregateElement(i) is ConstantInt))
					return false;
			}
			return true;
		}

		bool IsMaskedOut(int index) => ((Constant)mMask).GetAggregateElement(index).IsNullValue;
		bool IsAllTrue => (mMask is Constant) && ((Constant)mMask).IsAllOnesValue;

		Value Extract(Value vector, int index, StringView name = default) => mBuilder.ExtractElement(vector, mBuilder.GetInt64((.)index), name);
		Value Insert(Value vector, Value element, int index, StringView name = default) =>
			mBuilder.InsertElement(vector, element, mBuilder.GetInt64((.)index), name);
		Value ElementPointer(Value pointer, int index) =>
			mBuilder.GEP(mElementType, pointer, scope Value[](mBuilder.GetInt32((.)index)), default, .InBounds | .NUSW);

		/// Of an element of a vector with the alignment.
		uint64 ElementAlign(uint64 align) => MathExtras.CommonAlignment(align, (.)mElementType.PrimitiveSizeInBits / 8);

		void Erase(Value result = null)
		{
			if (result != null)
				mCall.ReplaceAllUsesWith(result);
			mCall.EraseFromParent();
		}

		/// If the mask is not v1i1, use scalar bit test operations. This generates
		/// better results on X86 at least.
		void MakeScalarMask()
		{
			if (mWidth != 1)
				mScalarMask = mBuilder.Cast(.BitCast, mMask, mBuilder.mContext.GetInt(mWidth), "scalar_mask");
		}

		Value MakePredicate(int index, StringView name)
		{
			if (mScalarMask == null)
				return Extract(mMask, index, name);
			let bit = mCall.Module.mDataLayout.mBigEndian ? mWidth - 1 - index : index;
			let masked = mBuilder.Binary(.And, mScalarMask, ConstantInt.Get(mScalarMask.mType, APInt.OneBit(mWidth, bit)));
			return mBuilder.Compare(.INE, masked, mBuilder.GetInt(mScalarMask.mType, 0));
		}

		/// Splits the block in front of the call, and goes on in a new block that is only reached if the predicate holds.
		void EnterBlock(Value predicate, StringView name)
		{
			mBefore = mAfter;
			BasicBlockUtils.SplitBlockAndInsertIfThenElse(predicate, mCall, false, null, out mInside, out mAfter);
			mInside.SetName(name);
			mBuilder.SetInsertPoint(mInside.mLast);
		}

		/// Goes on behind the conditional block.
		void LeaveBlock(bool rename = true)
		{
			if (rename)
				mAfter.SetName("else");
			mBuilder.SetInsertPoint(mAfter.mFirst, true);
		}

		PHINode Join(Value inside, Value before, StringView name)
		{
			let phi = mBuilder.Phi(inside.mType, name);
			phi.AddIncoming(inside, mInside);
			phi.AddIncoming(before, mBefore);
			return phi;
		}

		/// Translate a masked load intrinsic like
		/// <16 x i32 > @llvm.masked.load( <16 x i32>* %addr,
		///                               <16 x i1> %mask, <16 x i32> %passthru)
		/// to a chain of basic blocks, with loading element one-by-one if
		/// the appropriate mask bit is set
		bool ScalarizeMaskedLoad()
		{
			let ptr = mCall.GetOperand(0), src0 = mCall.GetOperand(2);
			let vectorType = mCall.mType;
			let align = mCall.GetParamAlign(0);
			SetTypes(vectorType, mCall.GetOperand(1));
			// Short-cut if the mask is all-true.
			if (IsAllTrue)
			{
				let load = mBuilder.Load(vectorType, ptr, align);
				load.CopyMetadata(mCall);
				load.TakeName(mCall);
				Erase(load);
				return false;
			}
			// Adjust alignment for the scalar instruction.
			let elementAlign = ElementAlign(align);
			// The result vector
			var result = src0;
			if (IsConstantIntVector(mMask))
			{
				for (int i < mWidth)
				{
					if (!IsMaskedOut(i))
						result = Insert(result, mBuilder.Load(mElementType, ElementPointer(ptr, i), elementAlign), i);
				}
				Erase(result);
				return false;
			}
			// Optimize the case where the "masked load" is a predicated load - that is,
			// where the mask is the splat of a non-constant scalar boolean. In that case,
			// use that splated value as the guard on a conditional vector load.
			if (VectorUtils.IsSplatValue(mMask, 0))
			{
				EnterBlock(Extract(mMask, 0, scope $"{mMask.Name}.first"), "cond.load");
				let load = mBuilder.Load(vectorType, ptr, align, scope $"{mCall.Name}.cond.load");
				load.CopyMetadata(mCall);
				LeaveBlock(false);
				let phi = Join(load, src0, default);
				phi.TakeName(mCall);
				Erase(phi);
				return true;
			}
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, default), "cond.load");
				let load = mBuilder.Load(mElementType, ElementPointer(ptr, i), elementAlign);
				let newResult = Insert(result, load, i);
				LeaveBlock();
				result = Join(newResult, result, "res.phi.else");
			}
			Erase(result);
			return true;
		}

		/// Translate a masked store intrinsic, like
		/// void @llvm.masked.store(<16 x i32> %src, <16 x i32>* %addr,
		///                               <16 x i1> %mask)
		/// to a chain of basic blocks, that stores element one-by-one if
		/// the appropriate mask bit is set
		bool ScalarizeMaskedStore()
		{
			let src = mCall.GetOperand(0), ptr = mCall.GetOperand(1);
			let align = mCall.GetParamAlign(1);
			SetTypes(src.mType, mCall.GetOperand(2));
			// Short-cut if the mask is all-true.
			if (IsAllTrue)
			{
				mBuilder.Store(src, ptr, align).CopyMetadata(mCall);
				Erase();
				return false;
			}
			// Adjust alignment for the scalar instruction.
			let elementAlign = ElementAlign(align);
			if (IsConstantIntVector(mMask))
			{
				for (int i < mWidth)
				{
					if (IsMaskedOut(i))
						continue;
					let element = Extract(src, i);
					mBuilder.Store(element, ElementPointer(ptr, i), elementAlign);
				}
				Erase();
				return false;
			}
			// Optimize the case where the "masked store" is a predicated store - that is,
			// when the mask is the splat of a non-constant scalar boolean. In that case,
			// optimize to a conditional store.
			if (VectorUtils.IsSplatValue(mMask, 0))
			{
				EnterBlock(Extract(mMask, 0, scope $"{mMask.Name}.first"), "cond.store");
				mBuilder.Store(src, ptr, align).CopyMetadata(mCall);
				Erase();
				return true;
			}
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, default), "cond.store");
				let element = Extract(src, i);
				mBuilder.Store(element, ElementPointer(ptr, i), elementAlign);
				LeaveBlock();
			}
			Erase();
			return true;
		}

		/// Translate a masked gather intrinsic like
		/// <16 x i32 > @llvm.masked.gather.v16i32( <16 x i32*> %Ptrs, i32 4,
		///                               <16 x i1> %Mask, <16 x i32> %Src)
		/// to a chain of basic blocks, with loading element one-by-one if
		/// the appropriate mask bit is set
		bool ScalarizeMaskedGather()
		{
			let ptrs = mCall.GetOperand(0);
			let align = mCall.GetParamAlign(0);
			SetTypes(mCall.mType, mCall.GetOperand(1));
			// The result vector
			var result = mCall.GetOperand(2);
			Value LoadElement(int i)
			{
				let ptr = Extract(ptrs, i, scope $"Ptr{i}");
				let load = mBuilder.Load(mElementType, ptr, align, scope $"Load{i}");
				return Insert(result, load, i, scope $"Res{i}");
			}
			// Shorten the way if the mask is a vector of constants.
			if (IsConstantIntVector(mMask))
			{
				for (int i < mWidth)
				{
					if (!IsMaskedOut(i))
						result = LoadElement(i);
				}
				Erase(result);
				return false;
			}
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, scope:: $"Mask{i}"), "cond.load");
				let newResult = LoadElement(i);
				LeaveBlock();
				result = Join(newResult, result, "res.phi.else");
			}
			Erase(result);
			return true;
		}

		/// Translate a masked scatter intrinsic, like
		/// void @llvm.masked.scatter.v16i32(<16 x i32> %Src, <16 x i32*>* %Ptrs, i32 4,
		///                                  <16 x i1> %Mask)
		/// to a chain of basic blocks, that stores element one-by-one if
		/// the appropriate mask bit is set.
		bool ScalarizeMaskedScatter()
		{
			let src = mCall.GetOperand(0), ptrs = mCall.GetOperand(1);
			let align = mCall.GetParamAlign(1);
			SetTypes(src.mType, mCall.GetOperand(2));
			void StoreElement(int i)
			{
				let element = Extract(src, i, scope $"Elt{i}");
				mBuilder.Store(element, Extract(ptrs, i, scope $"Ptr{i}"), align);
			}
			// Shorten the way if the mask is a vector of constants.
			if (IsConstantIntVector(mMask))
			{
				for (int i < mWidth)
				{
					if (!IsMaskedOut(i))
						StoreElement(i);
				}
				Erase();
				return false;
			}
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, scope:: $"Mask{i}"), "cond.store");
				StoreElement(i);
				LeaveBlock();
			}
			Erase();
			return true;
		}

		bool ScalarizeMaskedExpandLoad()
		{
			var ptr = mCall.GetOperand(0);
			let passThru = mCall.GetOperand(2);
			SetTypes(mCall.mType, mCall.GetOperand(1));
			// Adjust alignment for the scalar instruction.
			let elementAlign = ElementAlign(mCall.GetParamAlign(0));
			// Shorten the way if the mask is a vector of constants.
			// Create a build_vector pattern, with loads/poisons as necessary and then
			// shuffle blend with the pass through value.
			if (IsConstantIntVector(mMask))
			{
				int memIndex = 0;
				Value loaded = mBuilder.mContext.GetPoison(mCall.mType);
				let shuffleMask = scope List<int32>();
				for (int i < mWidth)
				{
					Value element;
					if (IsMaskedOut(i))
					{
						element = mBuilder.mContext.GetPoison(mElementType);
						shuffleMask.Add((.)(i + mWidth));
					}
					else
					{
						element = mBuilder.Load(mElementType, ElementPointer(ptr, memIndex++), elementAlign, scope:: $"Load{i}");
						shuffleMask.Add((.)i);
					}
					loaded = Insert(loaded, element, i, scope:: $"Res{i}");
				}
				Erase(mBuilder.Shuffle(loaded, passThru, shuffleMask));
				return false;
			}
			// The result vector
			var result = passThru;
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, scope:: $"Mask{i}"), "cond.load");
				let newResult = Insert(result, mBuilder.Load(mElementType, ptr, elementAlign), i);
				// Move the pointer if there are more blocks to come.
				let isLast = i + 1 == mWidth;
				let newPtr = isLast ? null : ElementPointer(ptr, 1);
				LeaveBlock();
				result = Join(newResult, result, "res.phi.else");
				if (!isLast)
					ptr = Join(newPtr, ptr, "ptr.phi.else");
			}
			Erase(result);
			return true;
		}

		bool ScalarizeMaskedCompressStore()
		{
			let src = mCall.GetOperand(0);
			var ptr = mCall.GetOperand(1);
			SetTypes(src.mType, mCall.GetOperand(2));
			// Adjust alignment for the scalar instruction.
			let elementAlign = ElementAlign(mCall.GetParamAlign(1));
			// Shorten the way if the mask is a vector of constants.
			if (IsConstantIntVector(mMask))
			{
				int memIndex = 0;
				for (int i < mWidth)
				{
					if (IsMaskedOut(i))
						continue;
					let element = Extract(src, i, scope:: $"Elt{i}");
					mBuilder.Store(element, ElementPointer(ptr, memIndex++), elementAlign);
				}
				Erase();
				return false;
			}
			MakeScalarMask();
			for (int i < mWidth)
			{
				EnterBlock(MakePredicate(i, scope:: $"Mask{i}"), "cond.store");
				mBuilder.Store(Extract(src, i), ptr, elementAlign);
				// Move the pointer if there are more blocks to come.
				let isLast = i + 1 == mWidth;
				let newPtr = isLast ? null : ElementPointer(ptr, 1);
				LeaveBlock();
				if (!isLast)
					ptr = Join(newPtr, ptr, "ptr.phi.else");
			}
			Erase();
			return true;
		}

		bool ScalarizeMaskedVectorHistogram()
		{
			// If we extend histogram to return a result someday (like the updated vector)
			// then we'll need to support it here.
			let ptrs = mCall.GetOperand(0), inc = mCall.GetOperand(1);
			SetTypes(ptrs.mType, mCall.GetOperand(2));
			mElementType = inc.mType;
			let align = mCall.Module.mDataLayout.ABIAlign(mElementType);
			void UpdateElement(int i)
			{
				let ptr = Extract(ptrs, i, scope $"Ptr{i}");
				let load = mBuilder.Load(mElementType, ptr, align, scope $"Load{i}");
				Value updated;
				switch (mCall.IntrinsicID)
				{
				case .ExperimentalVectorHistogramAdd: updated = mBuilder.Binary(.Add, load, inc);
				case .ExperimentalVectorHistogramUaddSat: updated = mBuilder.CallIntrinsic("llvm.uadd.sat", scope IRType[](mElementType), scope Value[](load, inc));
				case .ExperimentalVectorHistogramUmin: updated = mBuilder.CallIntrinsic("llvm.umin", scope IRType[](mElementType), scope Value[](load, inc));
				default: updated = mBuilder.CallIntrinsic("llvm.umax", scope IRType[](mElementType), scope Value[](load, inc));
				}
				mBuilder.Store(updated, ptr, align);
			}
			// Shorten the way if the mask is a vector of constants.
			if (IsConstantIntVector(mMask))
			{
				for (int i < mWidth)
				{
					if (!IsMaskedOut(i))
						UpdateElement(i);
				}
				Erase();
				return false;
			}
			for (int i < mWidth)
			{
				EnterBlock(Extract(mMask, i, scope:: $"Mask{i}"), "cond.histogram.update");
				UpdateElement(i);
				LeaveBlock();
			}
			Erase();
			return true;
		}
	}
}
