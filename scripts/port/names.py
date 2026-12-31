#!/usr/bin/env python3
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""How the names of LLVM's C++ map to ours, where the general rules of cpp2beef.py do not find them.

In templates, {0} is the object or the first argument, {1} the first argument of a method, and {*} all of them.
"""

import pathlib

# C++ class: our type. A type that is missing keeps its name.
TYPES = {
    "StringRef": "StringView", "Type": "IRType", "Function": "IRFunction", "Module": "Module", "LLVMContext": "Context", "BasicBlock": "BasicBlock",
    "SimpleValueType": "MVT", "NodeType": "int32", "TypeSize": "int", "ElementCount": "int", "Align": "uint64", "MaybeAlign": "uint64",
    "UnaryOperator": "UnaryOperator", "SDUse": "SDUse", "LSBaseSDNode": "LSBaseSDNode", "X86TargetMachine": "X86TargetMachine",
    "BitVector": "List<bool>", "SmallBitVector": "List<bool>", "raw_ostream": "String", "string": "String", "X86ISelAddressMode": "X86ISelAddressMode",
    "FixedPointSemantics": "FixedPointSemantics", "fltSemantics": "FloatKind", "MCPhysReg": "MCRegister", "Model": "CodeModel",
    "UndefPoisonKind": "UndefPoisonKind", "NodeId": "int",
}

# Types that are structs or primitives here: they are passed by ref where C++ takes a reference that is not const.
VALUES = {
    "SDValue", "EVT", "MVT", "APInt", "APFloat", "KnownBits", "SDLoc", "Register", "SDVTList", "MachinePointerInfo", "SDNodeFlags", "LLT", "DebugLoc",
    "ConstantRange", "AAMDNodes", "StringView", "SDUse", "CondCode", "LoadExtType", "MemIndexedMode", "MemIndexType", "MemOp", "int32", "KnownFPClass",
}

LOCALS = {"VT": "type", "DL": "loc", "dl": "loc", "DAG": "dag", "TLI": "tli", "CurDAG": "dag"}
RESERVED = {
    "params", "where", "extension", "checked", "in", "out", "ref", "var", "let", "is", "as", "new", "base", "this", "delegate", "function", "scope", "repeat",
    "mixin", "using", "namespace", "class", "struct", "enum", "const", "static", "public", "private", "protected", "internal", "override", "virtual",
    "abstract", "default", "case", "switch", "return", "yield", "typeof", "sizeof", "null", "true", "false", "operator", "implicit", "explicit",
    "interface", "readonly", "volatile", "append", "box", "defer", "fixed", "asm", "mut", "bool", "int", "char", "float", "double", "void", "do", "alloc",
    "alignof", "event", "sealed", "try", "catch", "throw", "goto", "extern", "inline", "stack", "some", "decltype", "comptype", "nullable", "strideof", "unchecked", "concrete", "isconst",
}

_INT = "{0}"
METHODS = {
    # SDValue and SDNode
    "SDValue.getNode": "{0}.mNode", "SDValue.getResNo": "{0}.mResNo", "SDValue.getValueType": "{0}.Type", "SDValue.getSimpleValueType": "{0}.SimpleType",
    "SDValue.getOperand": "{0}[{1}]", "SDValue.getValueSizeInBits": "{0}.Bits", "SDValue.getScalarValueSizeInBits": "{0}.ScalarBits",
    "SDValue.getConstantOperandVal": "{0}.GetConstantOperand({1})", "SDValue.getValue": "{0}.GetValue({1})", "SDValue.use_empty": "{0}.UseEmpty",
    "SDValue.setNode": "{0}.mNode = {1}", "SDValue.getDebugLoc": "{0}.mNode.mDebugLoc", "SDValue.isAnyAdd": "{0}.IsAnyAdd",
    "SDNode.getOpcode": "{0}.mOpcode", "SDNode.getOperand": "{0}[{1}]", "SDNode.getValueType": "{0}.GetType({1})", "SDNode.getSimpleValueType": "{0}.GetSimpleType({1})",
    "SDNode.getNumOperands": "{0}.NumOperands", "SDNode.getNumValues": "{0}.NumValues", "SDNode.getFlags": "{0}.mFlags", "SDNode.setFlags": "{0}.mFlags = {1}",
    "SDNode.getConstantOperandVal": "{0}.GetConstantOperand({1})", "SDNode.getConstantOperandAPInt": "{0}.GetConstantOperandAPInt({1})",
    "SDNode.getVTList": "{0}.mTypes", "SDNode.use_empty": "{0}.UseEmpty", "SDNode.users": "{0}.Users", "SDNode.uses": "{0}.Uses", "SDNode.ops": "{0}.Operands",
    "SDNode.op_values": "{0}.Operands", "SDNode.getNodeId": "{0}.mNodeID", "SDNode.setNodeId": "{0}.mNodeID = {1}", "SDNode.getIROrder": "{0}.mIROrder",
    "SDNode.getDebugLoc": "{0}.mDebugLoc", "SDNode.getAsZExtVal": "{0}.AsZExtValue", "SDNode.getAsAPIntVal": "{0}.AsAPIntValue", "SDNode.use_size": "{0}.UseCount",
    "SDNode.setCFIType": "{0}.mCFIType = {1}", "SDNode.getCFIType": "{0}.mCFIType", "SDNode.getCombinerWorklistIndex": "{0}.mCombinerWorklistIndex",
    "SDNode.setCombinerWorklistIndex": "{0}.mCombinerWorklistIndex = (.)({1})", "SDNode.dropFlags": "{0}.mFlags &= ~{1}", "SDNode.intersectFlagsWith": "{0}.mFlags &= {1}",
    "SDNode.getValueSizeInBits": "{0}.GetType({1}).Bits", "SDNode.isUndef": "{0}.IsUndef",
    "SDUse.getUser": "{0}.mUser", "SDUse.getNode": "{0}.Node", "SDUse.getValueType": "{0}.Type", "SDUse.get": "{0}.mValue",
    "SDVTList.VTs": "{0}.mTypes", "SDVTList.NumVTs": "{0}.mCount",
    "ConstantSDNode.getAPIntValue": "{0}.APIntValue", "ConstantSDNode.getZExtValue": "{0}.ZExtValue", "ConstantSDNode.getSExtValue": "{0}.SExtValue",
    "ConstantSDNode.getConstantIntValue": "{0}.mValue", "ConstantSDNode.isMaxSignedValue": "{0}.IsMaxSignedValue", "ConstantSDNode.isMinSignedValue": "{0}.IsMinSignedValue",
    "ConstantFPSDNode.getValueAPF": "{0}.APFValue", "ConstantFPSDNode.getConstantFPValue": "{0}.mValue",
    "MemSDNode.getMemoryVT": "{0}.mMemoryVT", "MemSDNode.getMemOperand": "{0}.mMMO", "MemSDNode.getAAInfo": "{0}.AAInfo", "MemSDNode.getAlign": "{0}.Align",
    "MemSDNode.writeMem": "{0}.WritesMemory", "MemSDNode.readMem": "{0}.ReadsMemory", "MemSDNode.getRawSubclassData": "{0}.RawSubclassData",
    "MemSDNode.getOriginalAlign": "{0}.BaseAlign", "StoreSDNode.getValue": "{0}.Val", "MaskedStoreSDNode.getValue": "{0}.Val", "AtomicSDNode.getVal": "{0}.Val",
    "MaskedScatterSDNode.getValue": "{0}.Val", "VPStoreSDNode.getValue": "{0}.Val", "MaskedGatherSDNode.getExtensionType": "{0}.ExtensionType",
    "ShuffleVectorSDNode.getMask": "{0}.Mask", "ShuffleVectorSDNode.getMaskElt": "{0}.Mask[{1}]",
    "GlobalAddressSDNode.getGlobal": "{0}.mGlobal", "GlobalAddressSDNode.getOffset": "{0}.mOffset", "GlobalAddressSDNode.getTargetFlags": "{0}.mTargetFlags",
    "ConstantPoolSDNode.getConstVal": "{0}.mValue", "ConstantPoolSDNode.getAlign": "{0}.mAlign", "ConstantPoolSDNode.getTargetFlags": "{0}.mTargetFlags",
    "ConstantPoolSDNode.getOffset": "{0}.mOffset", "ExternalSymbolSDNode.getSymbol": "{0}.mSymbol", "ExternalSymbolSDNode.getTargetFlags": "{0}.mTargetFlags",
    "MCSymbolSDNode.getMCSymbol": "{0}.mSymbol", "JumpTableSDNode.getIndex": "{0}.mIndex", "JumpTableSDNode.getTargetFlags": "{0}.mTargetFlags",
    "BlockAddressSDNode.getBlockAddress": "{0}.mAddress", "BlockAddressSDNode.getTargetFlags": "{0}.mTargetFlags", "BlockAddressSDNode.getOffset": "{0}.mOffset",
    "FrameIndexSDNode.getIndex": "{0}.mIndex", "RegisterSDNode.getReg": "{0}.mRegister", "CondCodeSDNode.get": "{0}.mCondition", "VTSDNode.getVT": "{0}.mVT",
    "AssertAlignSDNode.getAlign": "{0}.mAlign", "BasicBlockSDNode.getBasicBlock": "{0}.mBlock", "RegisterMaskSDNode.getRegMask": "{0}.mMask",
    "HandleSDNode.getValue": "{0}.Value", "MachineSDNode.memoperands": "{0}.mMemOperands", "MDNodeSDNode.getMD": "{0}.mMD", "SrcValueSDNode.getValue": "{0}.mValue",
    "LabelSDNode.getLabel": "{0}.mLabel",
    # SDNodeFlags
    **{f"SDNodeFlags.{accessor}{name}": template.replace("@", flag) for name, flag in {
        "NoUnsignedWrap": "NoUnsignedWrap", "NoSignedWrap": "NoSignedWrap", "Exact": "Exact", "Disjoint": "Disjoint", "NonNeg": "NonNeg", "NoNaNs": "NoNaNs",
        "NoInfs": "NoInfs", "NoSignedZeros": "NoSignedZeros", "AllowReciprocal": "AllowReciprocal", "AllowContract": "AllowContract", "SameSign": "SameSign",
        "ApproximateFuncs": "ApproximateFuncs", "AllowReassociation": "AllowReassociation", "NoFPExcept": "NoFPExcept", "Unpredictable": "Unpredictable",
        "InBounds": "InBounds", "NoConvergent": "NoConvergent"}.items()
       for accessor, template in {"has": "{0}.Has(.@)", "set": "{0} = {0}.With(.@, {1})"}.items()},
    # Types
    "EVT.getVectorNumElements": "{0}.Count", "MVT.getVectorNumElements": "{0}.Count", "EVT.getVectorMinNumElements": "{0}.Count", "MVT.getVectorMinNumElements": "{0}.Count",
    "EVT.getVectorElementCount": "{0}.Count", "MVT.getVectorElementCount": "{0}.Count",
    "EVT.getVectorElementType": "{0}.Scalar", "MVT.getVectorElementType": "{0}.Scalar", "EVT.getScalarType": "{0}.Scalar", "MVT.getScalarType": "{0}.Scalar",
    "MVT.getSizeInBits": "{0}.Bits", "MVT.getScalarSizeInBits": "{0}.ScalarBits", "MVT.getFixedSizeInBits": "{0}.Bits", "MVT.getHalfNumVectorElementsVT": "{0}.HalfCount",
    "MVT.getDoubleNumVectorElementsVT": "{0}.DoubleCount", "MVT.changeVectorElementType": "MVT.Vector({1}, {0}.Count)", "MVT.getStoreSize": "EVT({0}).StoreSize",
    "MVT.changeVectorElementTypeToInteger": "{0}.ChangeTypeToInteger()", "MVT.changeTypeToInteger": "{0}.ChangeTypeToInteger()",
    "EVT.getSimpleVT": "{0}.Simple", "EVT.getSizeInBits": "{0}.Bits", "EVT.getFixedSizeInBits": "{0}.Bits", "EVT.getScalarSizeInBits": "{0}.ScalarBits",
    "EVT.getStoreSize": "{0}.StoreSize", "EVT.getStoreSizeInBits": "{0}.StoreSizeInBits", "EVT.getTypeForEVT": "{0}.GetType({1})", "EVT.isPow2VectorType": "{0}.IsPow2Vector",
    "EVT.getHalfNumVectorElementsVT": "{0}.HalfCount", "EVT.getDoubleNumVectorElementsVT": "{0}.DoubleCount", "EVT.changeVectorElementType": "{0}.ChangeVectorElementType({2})",
    "EVT.changeTypeToInteger": "{0}.ChangeTypeToInteger()", "EVT.bitsGT": "{0}.BitsGT({1})", "EVT.getFltSemantics": "{0}.FloatKind", "MVT.getFltSemantics": "{0}.FloatKind",
    "EVT.getRoundIntegerType": "{0}.RoundInteger", "EVT.changeElementType": "{0}.ChangeElementType({2})", "EVT.getRawBits": "{0}.RawBits",
    "TypeSize.getFixedValue": _INT, "TypeSize.getKnownMinValue": _INT, "ElementCount.getFixedValue": _INT, "ElementCount.getKnownMinValue": _INT,
    "TypeSize.isScalable": "false", "ElementCount.isScalable": "false", "ElementCount.isVector": "({0} > 1)", "ElementCount.isScalar": "({0} == 1)",
    "FixedOrScalableQuantity.getFixedValue": _INT, "FixedOrScalableQuantity.getKnownMinValue": _INT, "FixedOrScalableQuantity.isScalable": "false",
    "FixedOrScalableQuantity.isKnownMultipleOf": "({0} % {1} == 0)", "FixedOrScalableQuantity.divideCoefficientBy": "({0} / {1})",
    "FixedOrScalableQuantity.multiplyCoefficientBy": "({0} * {1})", "FixedOrScalableQuantity.isKnownEven": "({0} % 2 == 0)",
    "FixedOrScalableQuantity.isNonZero": "({0} != 0)", "FixedOrScalableQuantity.isZero": "({0} == 0)", "Align.value": _INT, "Align::": "{1}",
    # APInt, APFloat, KnownBits
    "APInt.getBitWidth": "{0}.Width", "APInt.countr_zero": "{0}.CountTrailingZeros()", "APInt.countl_zero": "{0}.CountLeadingZeros()", "APInt.countr_one": "{0}.CountTrailingOnes()", "APInt.countl_one": "{0}.CountLeadingOnes()",
    "APInt.popcount": "{0}.PopCount", "APInt.getActiveBits": "{0}.ActiveBits", "APInt.getSignificantBits": "{0}.SignificantBits", "APInt.isMaxSignedValue": "{0}.IsSignedMax",
    "APInt.isMinSignedValue": "{0}.IsSignedMin", "APInt.getLimitedValue": "{0}.LimitedValue({1})", "APInt.trySExtValue": "{0}.TrySExtValue", "APInt.isPowerOf2": "{0}.IsPowerOf2",
    "APInt.ule": "{0}.ULe({1})", "APInt.ult": "{0}.ULt({1})", "APInt.uge": "{0}.UGe({1})", "APInt.ugt": "{0}.UGt({1})", "APInt.sle": "{0}.SLe({1})", "APInt.slt": "{0}.SLt({1})",
    "APInt.sge": "{0}.SGe({1})", "APInt.sgt": "{0}.SGt({1})", "APInt.zext": "{0}.ZExt({1})", "APInt.sext": "{0}.SExt({1})", "APInt.trunc": "{0}.Trunc({1})", "APInt.shl": "{0}.Shl({1})",
    "APInt.lshr": "{0}.LShr({1})", "APInt.ashr": "{0}.AShr({1})", "APInt.urem": "{0}.URem({1})", "APInt.srem": "{0}.SRem({1})", "APInt.udiv": "{0}.UDiv({1})", "APInt.sdiv": "{0}.SDiv({1})",
    "APInt.zextOrTrunc": "{0}.ZExtOrTrunc({1})", "APInt.sextOrTrunc": "{0}.SExtOrTrunc({1})", "APInt.zextOrSelf": "{0}.ZExtOrTrunc({1})", "APInt.eq": "({0} == {1})", "APInt.ne": "({0} != {1})",
    "APInt.extractBits": "{0}.Extract({1}, {2})", "APInt.extractBitsAsZExtValue": "{0}.Extract({1}, {2}).ZExtValue", "APInt.getNumSignBits": "{0}.NumSignBits",
    "APInt.logBase2": "{0}.LogBase2", "APInt.exactLogBase2": "{0}.ExactLogBase2", "APInt.lshrInPlace": "{0}.LshrInPlace({1})", "APInt.getBoolValue": "!{0}.IsZero",
    "APFloat.convert": "{0} = {0}.Convert({1})", "APFloat.bitcastToAPInt": "{0}.mBits", "APFloat.getSemantics": "{0}.mKind", "APFloat.changeSign": "{0} = -{0}",
    "APFloat.isNegZero": "({0}.IsZero && {0}.IsNegative)", "APFloat.isPosZero": "({0}.IsZero && !{0}.IsNegative)", "APFloat.isExactlyValue": "{0}.IsExactlyValue({1})",
    "APFloat.bitwiseIsEqual": "({0} == {1})",
    "KnownBits.Zero": "{0}.mZero", "KnownBits.One": "{0}.mOne", "KnownBits.getConstant": "{0}.Constant", "KnownBits.getMaxValue": "{0}.MaxValue", "KnownBits.getMinValue": "{0}.MinValue",
    # Containers
    **{f"{container}.{name}": template for container in ("SmallVector", "vector", "ArrayRef") for name, template in {
        "push_back": "{0}.Add({1})", "size": "{0}.Count", "empty": "{0}.IsEmpty", "back": "{0}.Back", "front": "{0}.Front", "pop_back": "{0}.PopBack()", "clear": "{0}.Clear()",
        "pop_back_val": "{0}.PopBack()", "resize": "{0}.Resize({*})", "reserve": "{0}.Reserve({1})", "append": "{0}.AddRange({*})", "assign": "{0}.Assign({*})", "emplace_back": "{0}.Add(.({*}))",
        "insert": "{0}.Insert({*})", "erase": "{0}.RemoveAt({*})", "slice": "{0}.Slice({*})", "drop_front": "{0}.Slice({1})", "drop_back": "{0}.Slice(0, {0}.Length - {1})", "data": "{0}.Ptr",
        "take_front": "{0}.Slice(0, {1})", "take_back": "{0}.Slice({0}.Length - {1})", "swap": "Swap!({0}, {1})", "vec": "{0}", "truncate": "{0}.Resize({1})", "equals": "{0}.SequenceEquals({1})"}.items()},
    "SmallPtrSet.insert": "{0}.Add({1})", "SmallPtrSet.count": "{0}.Contains({1})", "SmallPtrSet.contains": "{0}.Contains({1})", "SmallPtrSet.erase": "{0}.Remove({1})",
    "DenseSet.insert": "{0}.Add({1})", "DenseSet.count": "{0}.Contains({1})", "SmallSet.insert": "{0}.Add({1})", "SmallSet.count": "{0}.Contains({1})",
    "SmallSetVector.insert": "{0}.Add({1})", "SetVector.insert": "{0}.Add({1})", "SetVector.count": "{0}.Contains({1})",
    "DenseMap.count": "{0}.ContainsKey({1})", "DenseMap.contains": "{0}.ContainsKey({1})", "DenseMap.lookup": "{0}.GetValueOrDefault({1})", "DenseMap.erase": "{0}.Remove({1})",
    "optional.has_value": "{0}.HasValue", "optional.value": "{0}.Value", "optional.value_or": "({0} ?? {1})", "optional.reset": "{0} = null",
    "BitVector.size": "{0}.Count", "SmallBitVector.size": "{0}.Count",
    # The function and the module
    "SelectionDAG.getDataLayout": "{0}.mDataLayout", "SelectionDAG.getContext": "{0}.mContext", "SelectionDAG.getTargetLoweringInfo": "{0}.mTLI",
    "SelectionDAG.getMachineFunction": "{0}.mMF", "SelectionDAG.getTarget": "{0}.mTLI.mTM", "SelectionDAG.getUNDEF": "{0}.GetUndef({1})", "SelectionDAG.getPOISON": "{0}.GetPoison({1})",
    "SelectionDAG.getEntryNode": "{0}.EntryNode", "SelectionDAG.getRoot": "{0}.Root", "SelectionDAG.shouldOptForSize": "{0}.ShouldOptForSize", "SelectionDAG.getOptLevel": "{0}.mOptLevel",
    "SelectionDAG.getSetCC": "{0}.GetSetCC({*})", "SelectionDAG.getNOT": "{0}.GetNot({*})", "SelectionDAG.getSelectionDAGInfo": "{0}.mTSI", "SelectionDAG.getLibInfo": "{0}.mLibInfo",
    "SelectionDAG.getSubtarget": "mSubtarget", "SelectionDAG.salvageDebugInfo": "", "SelectionDAG.ComputeNumSignBits": "{0}.ComputeNumSignBits({*})",
    "SelectionDAG.getExtOrTrunc": "{0}.GetExtOrTrunc({*})", "SelectionDAG.getVTList": "{0}.GetVTList({*})",
    "MachineFunction.getFunction": "{0}.mSource", "MachineFunction.getFrameInfo": "{0}.mFrameInfo", "MachineFunction.getRegInfo": "{0}.mRegInfo", "MachineFunction.getTarget": "{0}.mTM",
    "Function.hasMinSize": "{0}.HasMinSize", "Function.hasOptSize": "{0}.HasOptSize", "Function.getCallingConv": "{0}.mCallingConv", "Function.hasFnAttribute": "{0}.HasFnAttribute({1})",
    "GlobalValue.getParent": "{0}.mModule", "Function.getParent": "{0}.mModule", "TargetMachine.getCodeModel": "{0}.mCodeModel", "TargetMachine.getOptLevel": "{0}.mOptLevel",
    "TargetMachine.isPositionIndependent": "{0}.IsPositionIndependent", "TargetLoweringBase.getTargetMachine": "{0}.mTM", "TargetLoweringBase.getPointerTy": "{0}.GetPointerTy({*})",
    "TargetLoweringBase.getTypeToTransformTo": "{0}.GetTypeToTransformTo({2})", "TargetLoweringBase.getTypeAction": "{0}.GetTypeAction({rest})",
    "TargetLoweringBase.getSetCCResultType": "{0}.GetSetCCResultType({1}, {3})", "SDNode.op_values": "{0}.Operands",
    "MachineFunction.getMachineMemOperand": "{0}.CreateMemOperand({*})", "MemSDNode.getSuccessOrdering": "{0}.mMemOperand.mOrdering", "MemSDNode.getSyncScopeID": "{0}.mMemOperand.mSyncScope",
    "SDNode.user_begin": "{0}.FirstUser", "X86Subtarget.hasAVX10_2": "{0}.HasAVX10_2", "X86Subtarget.getRegisterInfo": "{0}.mRegisterInfo", "X86Subtarget.getInstrInfo": "{0}.mInstrInfo",
    "TargetLoweringBase.isTypeLegal": "{0}.IsTypeLegal({1})", "MachineMemOperand.isLoad": "{0}.IsLoad", "MachineMemOperand.isStore": "{0}.IsStore",
    "MachinePointerInfo.getAddrSpace": "{0}.mAddressSpace", "MCInstrDesc.TSFlags": "{0}.mTSFlags", "TargetInstrInfo.get": "{0}.Get({1})",
}

# Functions that do not belong to a class, and static methods. The keys end with the name of the class, if there is one.
FUNCTIONS = {
    "isNullConstant": "{0}.IsNullConstant", "MVT.getVectorVT": "MVT.Vector({*})", "EVT.getVectorVT": "EVT.Vector({rest})", "MVT.getIntegerVT": "MVT.Integer({*})",
    "EVT.getIntegerVT": "EVT.Integer({rest})", "MVT.getFloatingPointVT": "MVT.FloatingPoint({*})", "EVT.getFloatingPointVT": "EVT.FloatingPoint({*})",
    "popcount": "MathExtras.PopCount({*})", "countr_zero": "MathExtras.CountTrailingZeros({*})", "countl_zero": "MathExtras.CountLeadingZeros({*})", "countr_one": "MathExtras.CountTrailingOnes({*})",
    "countl_one": "MathExtras.CountLeadingOnes({*})", "isPowerOf2_32": "MathExtras.IsPowerOf2({*})", "isPowerOf2_64": "MathExtras.IsPowerOf2({*})", "Log2_32": "MathExtras.Log2({*})", "Log2_64": "MathExtras.Log2({*})",
    "max": "Math.Max({*})", "min": "Math.Min({*})", "swap": "Swap!({*})", "commonAlignment": "MathExtras.CommonAlignment({*})", "Log2": "MathExtras.Log2({*})", "abs": "Math.Abs({*})",
    "Log2_32_Ceil": "MathExtras.Log2Ceil({*})", "PowerOf2Ceil": "MathExtras.PowerOf2Ceil({*})", "NextPowerOf2": "MathExtras.NextPowerOf2({*})", "bit_ceil": "MathExtras.PowerOf2Ceil({*})",
    "bit_width": "MathExtras.BitWidth({*})", "alignTo": "MathExtras.AlignTo({*})", "divideCeil": "MathExtras.DivideCeil({*})", "isUIntN": "MathExtras.IsUIntN({*})", "isIntN": "MathExtras.IsIntN({*})",
    "maskTrailingOnes": "MathExtras.MaskTrailingOnes({*})", "maskLeadingOnes": "MathExtras.MaskLeadingOnes({*})", "SignExtend64": "MathExtras.SignExtend64({*})", "isMask_64": "MathExtras.IsMask({*})",
    "isShiftedMask_64": "MathExtras.IsShiftedMask({*})", "isMask_32": "MathExtras.IsMask({*})", "report_fatal_error": "Runtime.FatalError({0})", "isSafeToCoalesce": "",
    "move": "{0}", "forward": "{0}", "make_pair": "({*})", "ArrayRef": "{0}", "reverse": "{0}.Reversed", "copysign": "Math.CopySign({*})", "bitwise": "",
    "bit_cast": "BitConverter.Convert({*})", "is_contained": "{0}.Contains({1})", "fill": "{0}.Fill({1})", "drop_begin": "{0}.Slice(1)",
    "APInt.getZero": "APInt.Zero({*})", "APInt.getAllOnes": "APInt.AllOnes({*})", "APInt.getSignMask": "APInt.SignedMin({*})", "APInt.getSignedMinValue": "APInt.SignedMin({*})",
    "APInt.getSignedMaxValue": "APInt.SignedMax({*})", "APInt.getOneBitSet": "APInt.OneBit({*})", "APInt.getMaxValue": "APInt.AllOnes({*})", "APInt.getMinValue": "APInt.Zero({*})",
    "APInt.getSplat": "APInt.Splat({*})", "APFloat.getZero": "APFloat.Zero({*})", "APFloat.getInf": "APFloat.Infinity({*})", "APFloat.getNaN": "APFloat.QuietNaN({*})",
    "APFloat.getQNaN": "APFloat.QuietNaN({*})", "APFloat.getLargest": "APFloat.Largest({*})",
    "TypeSize.getFixed": "{0}", "ElementCount.getFixed": "{0}", "Align": "{0}",
    "ISD.getSetCCInverse": "{0}.GetInverse({1})", "ISD.getSetCCSwappedOperands": "{0}.Swapped", "ISD.isSignedIntSetCC": "{0}.IsSignedInt", "ISD.isUnsignedIntSetCC": "{0}.IsUnsignedInt",
    "ISD.isIntEqualitySetCC": "{0}.IsIntEquality", "ISD.isFPEqualitySetCC": "{0}.IsFPEquality", "ISD.isTrueWhenEqual": "{0}.IsTrueWhenEqual", "ISD.getUnorderedFlavor": "{0}.UnorderedFlavor",
    "ISD.getSetCCOrOperation": "CondCode.Or({*})", "ISD.getSetCCAndOperation": "CondCode.And({*})",
    "SDPatternMatch.sd_match": "SDMatch({*})", "SDPatternMatch.sd_context_match": "SDContextMatch({*})",
    "ISD.matchUnaryPredicate": "SDPattern.MatchUnaryPredicate({*})", "ISD.matchBinaryPredicate": "SDPattern.MatchBinaryPredicate({*})",
    "MachinePointerInfo.getFixedStack": "MachinePointerInfo.FixedStack({*})", "APFloatBase.IEEEsingle": "FloatKind.Single", "APFloatBase.IEEEdouble": "FloatKind.Double",
    "APFloatBase.x87DoubleExtended": "FloatKind.X87", "Log2_64_Ceil": "MathExtras.Log2Ceil({*})", "has_single_bit": "MathExtras.IsPowerOf2({*})",
    "ISD.isBuildVectorOfConstantSDNodes": "SDPattern.IsBuildVectorOfConstants({*})", "X86.mayFoldLoad": "X86ISelHelpers.MayFoldLoad({*})",
    "getIntrinsicWithChain": "X86IntrinsicData.GetWithChain({*})", "getIntrinsicWithoutChain": "X86IntrinsicData.GetWithoutChain({*})",
}
del FUNCTIONS["isNullConstant"], FUNCTIONS["isSafeToCoalesce"], FUNCTIONS["bitwise"]

# Enumerators whose names differ: C++ enum name, enumerator: ours.
ENUMS = {
    "ISD.CondCode": "CondCode", "ISD.LoadExtType": "LoadExtType", "ISD.MemIndexedMode": "MemIndexedMode", "ISD.MemIndexType": "MemIndexType", "ISD.NodeType": "ISD",
    "CodeGenOptLevel": "CodeGenOptLevel", "CodeModel.Model": "CodeModel", "TargetLoweringBase.LegalizeAction": "LegalizeAction", "TargetLoweringBase.LegalizeTypeAction": "LegalizeTypeAction",
    "TargetLoweringBase.BooleanContent": "BooleanContent", "MVT.SimpleValueType": "MVT", "CombineLevel": "CombineLevel",
    "X86.CondCode": "int", "IntrinsicType": "X86IntrinsicType",
}
ENUMERATORS = {
    "LoadExtType.NON_EXTLOAD": "NonExtLoad", "LoadExtType.EXTLOAD": "ExtLoad", "LoadExtType.SEXTLOAD": "SExtLoad", "LoadExtType.ZEXTLOAD": "ZExtLoad",
    "MemIndexedMode.UNINDEXED": "Unindexed", "MemIndexedMode.PRE_INC": "PreInc", "MemIndexedMode.PRE_DEC": "PreDec", "MemIndexedMode.POST_INC": "PostInc", "MemIndexedMode.POST_DEC": "PostDec",
    "MemIndexType.SIGNED_SCALED": "SignedScaled", "MemIndexType.UNSIGNED_SCALED": "UnsignedScaled",
    "BooleanContent.UndefinedBooleanContent": "Undefined", "BooleanContent.ZeroOrOneBooleanContent": "ZeroOrOne", "BooleanContent.ZeroOrNegativeOneBooleanContent": "ZeroOrNegativeOne",
    "LegalizeTypeAction.TypeLegal": "Legal", "LegalizeTypeAction.TypePromoteInteger": "PromoteInteger", "LegalizeTypeAction.TypeExpandInteger": "ExpandInteger",
    "LegalizeTypeAction.TypeSoftenFloat": "SoftenFloat", "LegalizeTypeAction.TypeExpandFloat": "ExpandFloat", "LegalizeTypeAction.TypeScalarizeVector": "ScalarizeVector",
    "LegalizeTypeAction.TypeSplitVector": "SplitVector", "LegalizeTypeAction.TypeWidenVector": "WidenVector", "LegalizeTypeAction.TypeSoftPromoteHalf": "SoftPromoteHalf",
}


def x86_intrinsic(name):
    """The name in IR of an intrinsic of x86."""
    if not X86_INTRINSICS:
        for line in (pathlib.Path(__file__).resolve().parents[2] / "lib/data/intrinsics.txt").read_text().splitlines():
            if line.startswith("I llvm.x86."):
                full = line.split()[1]
                X86_INTRINSICS[full[5:].replace(".", "_")] = full
    return X86_INTRINSICS[name]


X86_INTRINSICS = {}
