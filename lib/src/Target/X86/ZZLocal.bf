// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using BeefLLVM.CodeGen;
namespace BeefLLVM.Target;
extension X86TargetLowering
{
	/// Whether numbers of the type are in SSE registers and not on the stack of the x87.
	public bool IsScalarFPTypeInSSEReg(EVT type) => ((type == MVT.f64) && mSubtarget.HasSSE2) || ((type == MVT.f32) && mSubtarget.HasSSE1) || (type == MVT.f16);
}
extension X86Subtarget
{
	public bool IsLegalToCallImmediateAddr => !Is64Bit;
}
