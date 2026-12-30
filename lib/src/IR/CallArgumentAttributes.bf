// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/InstrTypes.h (attributes of the arguments of a call)
using System;

namespace BeefLLVM.IR;

extension CallBase
{
	IRAttribute GetParamAttribute(int index, AttrKind kind) => mAttributes.GetParam(index)?.Get(kind) ?? CalledFunction?.mAttributes.GetParam(index)?.Get(kind);
	/// 0 if none is given.
	public uint64 GetParamStackAlign(int index) => mAttributes.GetParam(index)?.Get(.StackAlignment)?.mInt ?? 0;
	public uint64 GetGivenParamAlign(int index) => GetParamAttribute(index, .Alignment)?.mInt ?? 0;
	public IRType GetParamType(int index, AttrKind kind) => GetParamAttribute(index, kind)?.mType;
}
