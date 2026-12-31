# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Names of the classes of IR, in the form of names.py. Iterators over instructions and blocks become the objects themselves, and null the end."""
import re

# Classes of upstream that are instructions with some opcode here, and those that have a class of their own.
MEMORY = ["LoadInst", "StoreInst", "AtomicRMWInst", "AtomicCmpXchgInst"]
CALLS = ["CallInst", "InvokeInst", "CallBrInst", "IntrinsicInst", "MinMaxIntrinsic", "WithOverflowInst", "SaturatingInst", "MemSetInst", "MemCpyInst", "MemMoveInst", "MemTransferInst",
         "MemIntrinsic", "GCRelocateInst", "LifetimeIntrinsic", "ConstrainedFPIntrinsic", "AssumeInst"]
PLAIN = ["SelectInst", "FreezeInst", "ExtractElementInst", "InsertElementInst", "FenceInst", "VAArgInst", "TruncInst", "ZExtInst", "SExtInst", "FPTruncInst", "FPExtInst", "UIToFPInst",
         "SIToFPInst", "FPToUIInst", "FPToSIInst", "IntToPtrInst", "PtrToIntInst", "PtrToAddrInst", "BitCastInst", "AddrSpaceCastInst", "BranchInst", "SwitchInst", "IndirectBrInst",
         "ReturnInst", "UnreachableInst", "ResumeInst", "CatchPadInst", "CleanupPadInst", "CatchReturnInst", "CleanupReturnInst", "BinaryOperator", "UnaryOperator", "UnaryInstruction",
         "CastInst", "PossiblyDisjointInst", "PossiblyNonNegInst", "FuncletPadInst"]
OPERATORS = ["GEPOperator", "AddOperator", "SubOperator", "MulOperator", "ShlOperator", "LShrOperator", "AShrOperator", "ZExtOperator", "PtrToIntOperator", "PtrToAddrOperator",
             "BitCastOperator", "AddrSpaceCastOperator", "OverflowingBinaryOperator", "PossiblyExactOperator", "FPMathOperator", "Operator"]
CASTS = {**{name: "MemoryInst" for name in MEMORY}, "ICmpInst": "CmpInst", "FCmpInst": "CmpInst", "ExtractValueInst": "ValueIndexInst", "InsertValueInst": "ValueIndexInst",
         **{name: "CallBase" for name in CALLS}, **{name: "Instruction" for name in PLAIN}, **{name: "User" for name in OPERATORS}}

TYPES = {**CASTS, "CmpPredicate": "SameSignPredicate", "Predicate": "CmpPredicate", "BinaryOps": "Opcode", "CastOps": "Opcode", "IRBuilder": "FoldingBuilder", "IRBuilderBase": "FoldingBuilder",
         "AssertingVH": "Value", "PoisoningVH": "Value", "IntegerType": "IRType", "PointerType": "IRType", "VectorType": "IRType", "FixedVectorType": "IRType", "StructType": "IRType",
         "ArrayType": "IRType", "GEPNoWrapFlags": "GEPNoWrapFlags"}
VALUES = {"SameSignPredicate", "CmpPredicate", "Opcode", "BlockFrequency", "BranchProbability", "GEPNoWrapFlags", "SimplifyQuery", "TypeSize", "InstFlags", "FastMathFlags"}

_parent = "{0}.mParent"
METHODS = {
    # Values and users
    "Value.use_empty": "!{0}.HasUses", "Value.user_empty": "!{0}.HasUses", "Value.hasOneUse": "{0}.HasOneUse", "Value.user_back": "{0}.UserBack", "Value.getNumUses": "{0}.NumUses",
    "Value.users": "{0}.Users", "Value.uses": "{0}.Uses", "Value.getContext": "{0}.Context", "Value.getName": "{0}.Name", "Value.takeName": "{0}.TakeName({*})", "Value.getType": "{0}.mType",
    "Value.setName": "((Instruction){0}).SetName({*})", "Value.hasOneUser": "{0}.HasOneUser",
    "Use.getUser": "{0}.mUser", "Use.get": "{0}.mValue", "Use.set": "{0}.Set({*})", "Use.getOperandNo": "{0}.OperandIndex",
    "User.getOperand": "{0}.GetOperand({1})", "User.setOperand": "{0}.SetOperand({*})", "User.operands": "{0}.OperandUses", "User.operand_values": "{0}.Operands",
    "User.getNumOperands": "{0}.NumOperands", "User.getOperandUse": "{0}.mOperands[{1}]", "User.replaceUsesOfWith": "{0}.ReplaceUsesOfWith({*})",
    # Instructions
    "Instruction.getParent": _parent, "node_parent_access.getParent": _parent, "Instruction.getOpcode": "{0}.mOpcode", "BinaryOperator.getOpcode": "{0}.mOpcode", "CastInst.getOpcode": "{0}.mOpcode",
    "ilist_node_impl.getIterator": "{0}", "ilist_node_with_parent.getNextNode": "{0}.mNext", "ilist_node_with_parent.getPrevNode": "{0}.mPrev",
    "Instruction.getFunction": "{0}.Func", "Instruction.getModule": "{0}.Module", "Instruction.getDataLayout": "{0}.DataLayout", "Instruction.getDebugLoc": "{0}.DebugLoc",
    "Instruction.setDebugLoc": "{0}.DebugLoc = {1}", "Instruction.getStableDebugLoc": "{0}.DebugLoc", "Instruction.getMetadata": "{0}.GetMetadata({1})", "Instruction.hasMetadata": "{0}.GetMetadata({1}) != null",
    "Instruction.setMetadata": "{0}.SetMetadata({*})", "Instruction.copyMetadata": "{0}.CopyMetadata({*})", "Instruction.moveBefore": "{0}.MoveBefore({*})", "Instruction.moveAfter": "{0}.MoveAfter({*})",
    "Instruction.insertBefore": "{0}.InsertBefore({*})", "Instruction.insertAfter": "{0}.InsertAfter({*})", "Instruction.eraseFromParent": "{0}.EraseFromParent()",
    "Instruction.removeFromParent": "{0}.RemoveFromParent()", "Instruction.clone": "{0}.Clone()", "Instruction.isTerminator": "{0}.IsTerminator", "Instruction.isEHPad": "{0}.IsEHPad",
    "Instruction.isShift": "{0}.mOpcode.IsShift", "Instruction.isCast": "{0}.mOpcode.IsCast", "Instruction.isCommutative": "{0}.IsCommutative", "Instruction.getNumSuccessors": "{0}.NumSuccessors",
    "Instruction.getSuccessor": "{0}.GetSuccessor({1})", "Instruction.setSuccessor": "{0}.SetSuccessor({*})", "Instruction.mayHaveSideEffects": "{0}.MayHaveSideEffects",
    "Instruction.mayReadFromMemory": "{0}.MayReadMemory", "Instruction.mayWriteToMemory": "{0}.MayWriteMemory", "Instruction.mayReadOrWriteMemory": "{0}.MayReadOrWriteMemory",
    "Instruction.setHasNoUnsignedWrap": "{0}.SetHasNoUnsignedWrap({*})", "Instruction.setHasNoSignedWrap": "{0}.SetHasNoSignedWrap({*})", "Instruction.comesBefore": "{0}.ComesBefore({1})",
    "CastInst.getSrcTy": "{0}.GetOperand(0).mType", "CastInst.getDestTy": "{0}.mType", "AddrSpaceCastInst.getSrcAddressSpace": "{0}.GetOperand(0).mType.AddressSpace",
    "AddrSpaceCastInst.getDestAddressSpace": "{0}.mType.AddressSpace", "BinaryOperator.swapOperands": "{0}.SwapOperands(0, 1)",
    "CmpInst.getPredicate": "{0}.mPredicate", "CmpInst.setPredicate": "{0}.mPredicate = {1}", "CmpInst.getInversePredicate": "{0}.mPredicate.Inverse", "CmpInst.getSwappedPredicate": "{0}.mPredicate.Swapped",
    "ICmpInst.isEquality": "{0}.mPredicate.IsEquality", "ICmpInst.getSignedPredicate": "{0}.mPredicate.Signed", "CmpInst.isSigned": "{0}.mPredicate.IsSigned", "CmpInst.isUnsigned": "{0}.mPredicate.IsUnsigned",
    "ICmpInst.isRelational": "!{0}.mPredicate.IsEquality", "CmpInst.isEquality": "{0}.mPredicate.IsEquality", "CmpInst.getUnsignedPredicate": "{0}.mPredicate.Unsigned",
    "SelectInst.getCondition": "{0}.GetOperand(0)", "SelectInst.getTrueValue": "{0}.GetOperand(1)", "SelectInst.getFalseValue": "{0}.GetOperand(2)", "SelectInst.setCondition": "{0}.SetOperand(0, {1})",
    "SelectInst.setTrueValue": "{0}.SetOperand(1, {1})", "SelectInst.setFalseValue": "{0}.SetOperand(2, {1})", "SelectInst.swapValues": "{0}.SwapOperands(1, 2)",
    "BranchInst.isConditional": "{0}.NumOperands == 3", "BranchInst.isUnconditional": "{0}.NumOperands == 1", "BranchInst.getCondition": "{0}.GetOperand(0)", "BranchInst.setCondition": "{0}.SetOperand(0, {1})",
    "SwitchInst.getCondition": "{0}.GetOperand(0)", "SwitchInst.setCondition": "{0}.SetOperand(0, {1})", "ReturnInst.getReturnValue": "{0}.ReturnValue",
    "PHINode.getNumIncomingValues": "{0}.NumIncoming", "PHINode.getIncomingValue": "{0}.GetIncomingValue({1})", "PHINode.getIncomingBlock": "{0}.GetIncomingBlock({1})",
    "PHINode.setIncomingValue": "{0}.SetIncomingValue({*})", "PHINode.setIncomingBlock": "{0}.SetIncomingBlock({*})", "PHINode.addIncoming": "{0}.AddIncoming({*})",
    "PHINode.getIncomingValueForBlock": "{0}.GetValueFor({1})", "PHINode.incoming_values": "{0}.Operands", "PHINode.getBasicBlockIndex": "{0}.IndexOf({1})",
    # Memory
    "LoadInst.getPointerOperand": "{0}.Pointer", "StoreInst.getPointerOperand": "{0}.Pointer", "AtomicRMWInst.getPointerOperand": "{0}.Pointer", "AtomicCmpXchgInst.getPointerOperand": "{0}.Pointer",
    "LoadInst.getAlign": "{0}.mAlign", "StoreInst.getAlign": "{0}.mAlign", "LoadInst.setAlignment": "{0}.mAlign = {1}", "StoreInst.setAlignment": "{0}.mAlign = {1}",
    "LoadInst.isSimple": "{0}.IsSimpleAccess", "StoreInst.isSimple": "{0}.IsSimpleAccess", "LoadInst.isVolatile": "{0}.IsVolatile", "StoreInst.isVolatile": "{0}.IsVolatile",
    "StoreInst.getValueOperand": "{0}.GetOperand(0)", "LoadInst.getPointerAddressSpace": "{0}.Pointer.mType.AddressSpace", "StoreInst.getPointerAddressSpace": "{0}.Pointer.mType.AddressSpace",
    "AtomicRMWInst.getPointerAddressSpace": "{0}.Pointer.mType.AddressSpace", "AtomicCmpXchgInst.getPointerAddressSpace": "{0}.Pointer.mType.AddressSpace", "AtomicRMWInst.getValOperand": "{0}.GetOperand(1)",
    "AtomicCmpXchgInst.getCompareOperand": "{0}.GetOperand(1)", "AtomicCmpXchgInst.getNewValOperand": "{0}.GetOperand(2)", "Instruction.isAtomic": "{0}.IsAtomic", "Instruction.isVolatile": "{0}.IsVolatile",
    "AllocaInst.isStaticAlloca": "{0}.IsStatic", "AllocaInst.setAlignment": "{0}.mAlign = {1}", "AllocaInst.getAlign": "{0}.mAlign", "AllocaInst.getAllocatedType": "{0}.mAllocatedType",
    "GetElementPtrInst.getPointerOperand": "{0}.GetOperand(0)", "GetElementPtrInst.getSourceElementType": "{0}.mSourceType", "GetElementPtrInst.isInBounds": "{0}.IsInBounds",
    "GetElementPtrInst.getNumIndices": "({0}.NumOperands - 1)", "GetElementPtrInst.hasIndices": "{0}.NumOperands > 1", "GetElementPtrInst.getAddressSpace": "{0}.mType.AddressSpace",
    "GetElementPtrInst.getResultElementType": "{0}.GEPResultElementType", "GetElementPtrInst.indices": "{0}.Indices",
    "GEPOperator.getPointerOperand": "{0}.GetOperand(0)", "GEPOperator.getSourceElementType": "{0}.GEPSourceType", "GEPOperator.isInBounds": "{0}.IsInBounds",
    "ExtractValueInst.getNumIndices": "{0}.mIndices.Count", "ExtractValueInst.getIndices": "{0}.mIndices", "InsertValueInst.getIndices": "{0}.mIndices", "ExtractValueInst.getAggregateOperand": "{0}.GetOperand(0)",
    # Calls
    "CallBase.getArgOperand": "{0}.GetOperand({1})", "CallBase.setArgOperand": "{0}.SetOperand({*})", "CallBase.arg_size": "{0}.mNumArgs", "CallBase.args": "{0}.Args", "CallBase.getCalledFunction": "{0}.CalledFunction",
    "CallBase.getCalledOperand": "{0}.Callee", "CallBase.isInlineAsm": "{0}.Callee is InlineAsm", "IntrinsicInst.getIntrinsicID": "{0}.IntrinsicID", "CallBase.getIntrinsicID": "{0}.IntrinsicID",
    "CallBase.hasFnAttr": "{0}.HasFnAttr({1})", "CallBase.getFunctionType": "{0}.mFunctionType", "CallBase.getCallingConv": "{0}.mCallingConv", "Function.getIntrinsicID": "{0}.IntrinsicID",
    # Blocks and functions
    "BasicBlock.getParent": "{0}.mFunc", "BasicBlock.getTerminator": "{0}.Terminator", "BasicBlock.getSinglePredecessor": "{0}.SinglePredecessor", "BasicBlock.getUniquePredecessor": "{0}.UniquePredecessor",
    "BasicBlock.getSingleSuccessor": "{0}.SingleSuccessor", "BasicBlock.getUniqueSuccessor": "{0}.UniqueSuccessor", "BasicBlock.getFirstInsertionPt": "{0}.FirstInsertionPoint",
    "BasicBlock.getFirstNonPHIIt": "{0}.FirstNonPhi", "BasicBlock.getFirstNonPHI": "{0}.FirstNonPhi", "BasicBlock.getFirstNonPHIOrDbg": "{0}.FirstNonPhi", "BasicBlock.phis": "{0}.Phis", "BasicBlock.isEHPad": "{0}.IsEHPad",
    "BasicBlock.hasAddressTaken": "{0}.HasAddressTaken", "BasicBlock.eraseFromParent": "{0}.EraseFromParent()", "BasicBlock.front": "{0}.mFirst", "BasicBlock.back": "{0}.mLast", "BasicBlock.empty": "{0}.mFirst == null",
    "BasicBlock.splitBasicBlock": "BasicBlockUtils.SplitBasicBlock({*})", "BasicBlock.moveAfter": "BasicBlockUtils.MoveAfter({0}, {1})", "BasicBlock.moveBefore": "BasicBlockUtils.MoveBefore({0}, {1})",
    "BasicBlock.getDataLayout": "{0}.mFunc.DataLayout", "Function.getEntryBlock": "{0}.mFirst", "Function.size": "{0}.NumBlocks", "Function.hasOptSize": "{0}.HasOptSize", "Function.hasFnAttribute": "{0}.HasFnAttribute({1})",
    "BasicBlock.replacePhiUsesWith": "BasicBlockUtils.ReplacePhiUsesWith({0}, {*})",
    "Function.getDataLayout": "{0}.DataLayout", "Argument.getParent": "{0}.mFunc", "Argument.hasSExtAttr": "{0}.HasAttribute(.SExt)", "Argument.hasZExtAttr": "{0}.HasAttribute(.ZExt)",
    # Constants and types
    "ConstantInt.getValue": "{0}.mValue", "ConstantInt.getZExtValue": "{0}.ZExtValue", "ConstantInt.getSExtValue": "{0}.SExtValue", "ConstantInt.isZero": "{0}.mValue.IsZero", "ConstantInt.isOne": "{0}.mValue.IsOne",
    "ConstantInt.getLimitedValue": "{0}.mValue.GetLimitedValue({*})", "ConstantInt.getBitWidth": "{0}.mType.BitWidth", "ConstantInt.isNegative": "{0}.mValue.IsNegative", "ConstantInt.isMinusOne": "{0}.mValue.IsAllOnes",
    "ConstantInt.uge": "{0}.Uge({1})", "Constant.isNullValue": "{0}.IsNullValue", "Constant.isAllOnesValue": "ConstantFold.IsAllOnes({0})", "ConstantFP.getValueAPF": "{0}.mValue", "ConstantFP.getValue": "{0}.mValue",
    "Constant.getAggregateElement": "{0}.GetElement({1})",
    "Type.isIntegerTy": "{0}.⟦IsInteger⟧({1})", "Type.isVectorTy": "{0}.IsVector", "Type.isPointerTy": "{0}.IsPointer", "Type.isFloatingPointTy": "{0}.IsFloatingPoint", "Type.isVoidTy": "{0}.IsVoid",
    "Type.isStructTy": "{0}.IsStruct", "Type.isArrayTy": "{0}.IsArray", "Type.isAggregateType": "{0}.IsAggregate", "Type.isScalableTy": "{0}.IsScalable", "Type.isPtrOrPtrVectorTy": "{0}.IsPtrOrPtrVector",
    "Type.isIntOrIntVectorTy": "{0}.IsIntOrIntVector", "Type.isFPOrFPVectorTy": "{0}.IsFPOrFPVector", "Type.isIntOrPtrTy": "({0}.IsInteger || {0}.IsPointer)", "Type.isHalfTy": "{0}.mKind == .Half",
    "Type.isFloatTy": "{0}.mKind == .Float", "Type.isDoubleTy": "{0}.mKind == .Double", "Type.getIntegerBitWidth": "{0}.BitWidth", "IntegerType.getBitWidth": "{0}.BitWidth", "Type.getScalarSizeInBits": "{0}.ScalarSizeInBits",
    "Type.getPointerAddressSpace": "{0}.AddressSpace", "PointerType.getAddressSpace": "{0}.AddressSpace", "Type.getPrimitiveSizeInBits": "{0}.PrimitiveSizeInBits", "Type.getScalarType": "{0}.ScalarType",
    "VectorType.getElementType": "{0}.ElementType", "VectorType.getElementCount": "{0}.ElementCount", "FixedVectorType.getNumElements": "{0}.MinNumElements", "Type.getContainedType": "{0}.mContained[{1}]",
    "Type.getWithNewBitWidth": "{0}.WithNewBitWidth({1})", "Type.getWithNewType": "{0}.WithNewType({1})", "Type.isSized": "{0}.IsSized", "Type.isLabelTy": "{0}.IsLabel", "Type.isTokenTy": "{0}.IsToken",
    "DataLayout.getTypeSizeInBits": "{0}.TypeSizeInBits({1})", "DataLayout.getTypeStoreSize": "{0}.TypeStoreSize({1})", "DataLayout.getTypeAllocSize": "{0}.TypeAllocSize({1})",
    "DataLayout.getTypeStoreSizeInBits": "{0}.TypeStoreSizeInBits({1})", "DataLayout.typeSizeEqualsStoreSize": "{0}.TypeSizeEqualsStoreSize({1})",
    "DataLayout.getPointerSizeInBits": "{0}.PointerBits({1})", "DataLayout.getIndexSizeInBits": "{0}.IndexBits({1})", "DataLayout.getIntPtrType": "{0}.GetIntPtrType({1})", "DataLayout.getIndexType": "{0}.GetIndexType({1})",
    "DataLayout.getIndexTypeSizeInBits": "{0}.IndexBits({1}.AddressSpace)", "DataLayout.isLittleEndian": "!{0}.mBigEndian", "DataLayout.isBigEndian": "{0}.mBigEndian",
    "DataLayout.getABITypeAlign": "{0}.ABIAlign({1})", "DataLayout.getPrefTypeAlign": "{0}.PreferredAlign({1})", "DataLayout.isNonIntegralPointerType": "{0}.IsNonIntegralPointerType({1})",
    "StructLayout.getElementOffset": "{0}.mOffsets[{1}]", "StructLayout.getSizeInBytes": "{0}.mSize",
    # Loops and frequencies
    "LoopInfoBase.getLoopFor": "{0}.GetLoopFor({1})", "LoopBase.getLoopPreheader": "{0}.Preheader", "LoopBase.getLoopLatch": "{0}.Latch", "LoopBase.getHeader": "{0}.mHeader", "LoopBase.contains": "{0}.Contains({1})",
    "LoopBase.getParentLoop": "{0}.Parent", "LoopBase.getSubLoops": "{0}.mSubLoops", "Loop.isLoopInvariant": "{0}.IsInvariant({1})", "LoopBase.getExitingBlock": "{0}.ExitingBlock", "LoopBase.getExitBlock": "{0}.ExitBlock",
    "LoopBase.isLoopSimplifyForm": "{0}.IsSimplifyForm", "Loop.isLoopSimplifyForm": "{0}.IsSimplifyForm", "LoopBase.getLoopDepth": "{0}.Depth", "LoopInfoBase.getLoopDepth": "{0}.GetLoopDepth({1})",
    "BlockFrequencyInfo.getBlockFreq": "{0}[{1}]", "BlockFrequencyInfo.setBlockFreq": "{0}[{1}] = {2}", "DominatorTreeBase.dominates": "{0}.Dominates({*})", "DominatorTreeBase.isReachableFromEntry": "{0}.IsReachable({1})",
    "DominatorTree.isReachableFromEntry": "{0}.IsReachable({1})",
    "BranchProbabilityInfo.getEdgeProbability": "{0}.GetEdgeProbability({*})",
    # The builder
    "IRBuilderBase.SetInsertPoint": "{0}.SetInsertPoint({*})", "IRBuilderBase.SetCurrentDebugLocation": "{0}.mLocation = {1}", "IRBuilderBase.CreateGEP": "{0}.GEP({*})", "IRBuilderBase.CreatePtrAdd": "{0}.PtrAdd({*})",
    "IRBuilderBase.CreateInBoundsGEP": "{0}.⟦InBounds⟧GEP({*})", "IRBuilderBase.CreatePHI": "{0}.Phi({1}, {3})", "IRBuilderBase.CreateCall": "{0}.Call({*})", "IRBuilderBase.CreateIntrinsic": "{0}.CallIntrinsic({*})",
    "IRBuilderBase.CreateCmp": "{0}.Compare({*})", "IRBuilderBase.CreateICmp": "{0}.Compare({*})", "IRBuilderBase.CreateFCmp": "{0}.Compare({*})", "IRBuilderBase.CreateSelect": "{0}.Select({*})",
    "IRBuilderBase.CreateBinOp": "{0}.Binary({*})", "IRBuilderBase.CreateBr": "{0}.Br({1})", "IRBuilderBase.CreateCondBr": "{0}.CondBr({*})", "IRBuilderBase.CreateUnreachable": "{0}.Unreachable()",
    "IRBuilderBase.CreateBitCast": "{0}.Cast(.BitCast, {*})", "IRBuilderBase.CreatePointerCast": "{0}.PointerCast({*})", "IRBuilderBase.CreateIntCast": "{0}.IntegerCast({*})",
    "IRBuilderBase.CreateNUWAdd": "{0}.Binary(.Add, {1}, {2}, {3}, .NUW)", "IRBuilderBase.CreateNSWAdd": "{0}.Binary(.Add, {1}, {2}, {3}, .NSW)", "IRBuilderBase.CreateNot": "{0}.Binary(.Xor, {1}, {1}.mType.mContext.GetAllOnes({1}.mType))",
    "IRBuilderBase.CreateExtractValue": "{0}.ExtractValue({1}, scope uint32[]({2}), {3})", "IRBuilderBase.CreateInsertValue": "{0}.InsertValue({1}, {2}, scope uint32[]({3}))",
    "IRBuilderBase.CreateExtractElement": "{0}.ExtractElement({*})", "IRBuilderBase.CreateInsertElement": "{0}.InsertElement({*})", "IRBuilderBase.CreateShuffleVector": "{0}.Shuffle({*})",
    "IRBuilderBase.CreateVectorSplat": "{0}.VectorSplat({*})", "IRBuilderBase.CreateLoad": "{0}.Load({*})", "IRBuilderBase.CreateAlignedLoad": "{0}.Load({*})", "IRBuilderBase.CreateAlignedStore": "{0}.Store({*})",
    "IRBuilderBase.getTrue": "{0}.mContext.GetBool(true)", "IRBuilderBase.getFalse": "{0}.mContext.GetBool(false)", "IRBuilderBase.getInt32": "{0}.GetInt32({1})", "IRBuilderBase.getInt64": "{0}.GetInt64({1})",
    "IRBuilderBase.getPtrTy": "{0}.mContext.GetPointer({1})", "IRBuilderBase.getInt8Ty": "{0}.mContext.Int8Type", "IRBuilderBase.getInt1Ty": "{0}.mContext.Int1Type", "IRBuilderBase.getInt32Ty": "{0}.mContext.Int32Type",
    "IRBuilderBase.getInt64Ty": "{0}.mContext.Int64Type", "IRBuilderBase.getInt": "{0}.mContext.GetInt({1})", "IRBuilderBase.getContext": "{0}.mContext",
    # Containers
    "SetVector.empty": "{0}.IsEmpty", "SetVector.clear": "{0}.Clear()", "SetVector.pop_back_val": "{0}.PopBack()", "MapVector.empty": "{0}.IsEmpty", "MapVector.clear": "{0}.Clear()", "SmallPtrSetImplBase.empty": "{0}.IsEmpty",
    "SmallPtrSetImplBase.clear": "{0}.Clear()", "SmallPtrSetImplBase.size": "{0}.Count", "DenseMapBase.clear": "{0}.Clear()", "DenseMapBase.size": "{0}.Count", "ValueMap.clear": "{0}.Clear()", "SmallSet.clear": "{0}.Clear()",
    "unique_ptr.get": "{0}",
}
METHODS |= {f"IRBuilderBase.Create{name}": "{0}.Binary(.%s, {*})" % name for name in ("Add", "Sub", "Mul", "And", "Or", "Xor", "Shl", "LShr", "AShr", "UDiv", "SDiv", "URem", "SRem", "FAdd", "FSub", "FMul", "FDiv")}
METHODS |= {f"IRBuilderBase.Create{name}": "{0}.Cast(.%s, {*})" % name for name in ("Trunc", "ZExt", "SExt", "PtrToInt", "IntToPtr", "FPTrunc", "FPExt", "UIToFP", "SIToFP", "FPToUI", "FPToSI", "AddrSpaceCast")}
METHODS |= {f"IRBuilderBase.CreateICmp{name}": "{0}.Compare(.I%s, {*})" % name for name in ("EQ", "NE", "UGT", "UGE", "ULT", "ULE", "SGT", "SGE", "SLT", "SLE")}

FUNCTIONS = {
    "PatternMatch.match": "Match({*})", "llvm.predecessors": "{0}.Predecessors", "llvm.successors": "{0}.Successors", "llvm.pred_empty": "!{0}.HasPredecessors", "llvm.make_early_inc_range": "{0}",
    "llvm.pred_begin": "{0}.Predecessors", "llvm.append_range": "{0}.AddRange({1})", "std.swap": "Swap!({0}, {1})", "llvm.DeleteDeadBlock": "BasicBlockUtils.DeleteDeadBlock({0})",
    "llvm.RecursivelyDeleteTriviallyDeadInstructions": "Local.RecursivelyDeleteTriviallyDeadInstructions({*})", "llvm.extractBranchWeights": "ProfData.Extract({*})",
    "ConstantInt.get": "{0}.mContext.GetInt({*})", "ConstantInt.getTrue": "{0}.mContext.GetBool(true)", "ConstantInt.getFalse": "{0}.mContext.GetBool(false)", "Constant.getNullValue": "{0}.mContext.GetNull({0})",
    "Constant.getAllOnesValue": "{0}.mContext.GetAllOnes({0})", "ConstantInt.getSigned": "{0}.mContext.GetInt({0}, (uint64)({1}), true)", "PoisonValue.get": "{0}.mContext.GetPoison({0})", "UndefValue.get": "{0}.mContext.GetUndef({0})",
    "ConstantPointerNull.get": "{0}.mContext.GetNull({0})", "ConstantVector.getSplat": "ConstantVector.Splat({*})", "ConstantExpr.getNeg": "⟦Negate⟧({0})",
    "Type.getIntNTy": "{0}.GetInt({1})", "IntegerType.get": "{0}.GetInt({1})", "Type.getInt1Ty": "{0}.Int1Type", "Type.getInt8Ty": "{0}.Int8Type", "Type.getInt32Ty": "{0}.Int32Type", "Type.getInt64Ty": "{0}.Int64Type",
    "PointerType.get": "{0}.GetPointer({1})", "FixedVectorType.get": "IRType.Vector({0}, (uint64)({1}))", "VectorType.get": "IRType.Vector({*})",
    "CmpInst.getSwappedPredicate": "{0}.Swapped", "CmpInst.getInversePredicate": "{0}.Inverse", "ICmpInst.isEquality": "{0}.IsEquality", "ICmpInst.isSigned": "{0}.IsSigned", "ICmpInst.isUnsigned": "{0}.IsUnsigned",
    "BasicBlock.Create": "⟦NewBlock⟧({*})", "EVT.getEVT": "EVT.Of({0})", "GetElementPtrInst.Create": "GetElementPtrInst.Create({*})",
}

def finish(text):
    """The enumerators of predicates, opcodes and the like in our form."""
    text = re.sub(r"\b(?:CmpInst|ICmpInst|FCmpInst|CmpPredicate|SameSignPredicate)\.ICMP_(\w+)", r"CmpPredicate.I\1", text)
    text = re.sub(r"\b(?:CmpInst|ICmpInst|FCmpInst|CmpPredicate|SameSignPredicate)\.FCMP_(\w+)", lambda m: "CmpPredicate." + {"FALSE": "FFalse", "TRUE": "FTrue"}.get(m[1], m[1]), text)
    text = re.sub(r"\b(?:CmpInst|ICmpInst)\.BAD_\w+", "CmpPredicate.FFalse", text)
    text = re.sub(r"\b(==|!=|case) CmpPredicate\.", r"\1 .", text)
    text = re.sub(r"\bInstruction\.(?=(?:%s)\b)" % "|".join(OPCODES), "Opcode.", text)
    text = re.sub(r"\b(==|!=|case) Opcode\.", r"\1 .", text)
    text = re.sub(r"\b(==|!=|case) IntrinsicID\.", r"\1 .", text)
    text = re.sub(r"\bLLVMContext\.MD_(\w+)", lambda m: "(.)MDKind." + "".join(part[:1].upper() + part[1:] for part in m[1].split("_")), text)
    text = re.sub(r"\bAttribute\.(\w+)", r".\1", text)
    text = re.sub(r"\.⟦IsInteger⟧\(\)", ".IsInteger", text)
    text = re.sub(r"\.⟦IsInteger⟧\(", ".IsIntegerOf(", text)
    text = re.sub(r"!!([\w.]+\.HasUses)", r"\1", text)
    text = re.sub(r"!([\w.\[\]()]+)\.NumOperands == 3\b", r"(\1.NumOperands == 1)", text)
    text = re.sub(r"!([\w.\[\]()]+)\.NumOperands == 1\b", r"(\1.NumOperands == 3)", text)
    text = re.sub(r"\(\(Instruction\)(\w+)\)\.SetName", r"\1.SetName", text)
    text = re.sub(r"\bAPInt\*", "APInt", text)
    text = re.sub(r"-?\*(cmpC|addC|c\d?|\w*C)\b(?=[ )])", lambda m: m[0].replace("*", ""), text)
    text = re.sub(r"APInt (\w+) = null;", r"APInt \1 = default;", text)
    text = re.sub(r", (?:, )+(?=\))|, (?=\))", "", text)
    return text


OPCODES = ("Ret Br Switch IndirectBr Invoke Resume Unreachable CleanupRet CatchRet CatchSwitch CallBr FNeg Add FAdd Sub FSub Mul FMul UDiv SDiv FDiv URem SRem FRem Shl LShr AShr And Or Xor Alloca Load Store "
           "GetElementPtr Fence AtomicCmpXchg AtomicRMW Trunc ZExt SExt FPToUI FPToSI UIToFP SIToFP FPTrunc FPExt PtrToInt PtrToAddr IntToPtr BitCast AddrSpaceCast CleanupPad CatchPad ICmp FCmp PHI Call Select "
           "VAArg ExtractElement InsertElement ShuffleVector ExtractValue InsertValue LandingPad Freeze").split()
