// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of further queries of llvm/include/llvm/TargetParser/Triple.h
using System;

namespace BeefLLVM.TargetParser;

extension Triple
{
	public bool IsOSBinFormatELF
	{
		get
		{
			// The environment may name the format.
			if (mEnvironment.EndsWith("elf"))
				return true;
			if (mEnvironment.EndsWith("coff") || mEnvironment.EndsWith("macho") || mEnvironment.EndsWith("wasm") || mEnvironment.EndsWith("goff"))
				return false;
			return !IsWindows && !IsDarwin && !IsAIX && !IsWasm && !IsDXIL && !IsPhysicalSPIRV && !mOS.StartsWith("uefi") && !mOS.StartsWith("zos");
		}
	}
	public bool IsDXIL => mArch.StartsWith("dxil");
	public bool IsNVPTX => mArch.StartsWith("nvptx");
	public bool IsMIPS => mArch.StartsWith("mips");
	public bool IsLoongArch => mArch.StartsWith("loongarch");

	public bool IsMacOSX => mOS.StartsWith("macos") || mOS.StartsWith("darwin");
	/// tvOS counts as iOS.
	public bool IsIOS => mOS.StartsWith("ios") || mOS.StartsWith("tvos");
	public bool IsWatchOS => mOS.StartsWith("watchos");
	public bool IsDarwin => IsMacOSX || IsIOS || IsWatchOS || mOS.StartsWith("driverkit") || mOS.StartsWith("xros") || mOS.StartsWith("visionos") || mOS.StartsWith("bridgeos");
	public bool IsLinux => mOS.StartsWith("linux");
	public bool IsFreeBSD => mOS.StartsWith("freebsd");
	public bool IsSolaris => mOS.StartsWith("solaris");
	public bool IsEmscripten => mOS.StartsWith("emscripten");
	public bool IsPS => mOS.StartsWith("ps4") || mOS.StartsWith("ps5") || (((mVendor == "scei") || (mVendor == "sie")) && mOS.IsEmpty && IsX86_64);

	public bool IsCygwin => IsWindows && mEnvironment.StartsWith("cygnus");
	public bool IsMinGW => IsWindows && mEnvironment.StartsWith("gnu");
	public bool IsCygMing => IsCygwin || IsMinGW;
	/// Uses the C runtime of Microsoft, directly or through MinGW.
	public bool IsMSVCRT => IsWindows && !IsCygwin && !IsMinGW && !mEnvironment.StartsWith("itanium");

	public bool IsGNUEnvironment => mEnvironment.StartsWith("gnu") || mEnvironment.StartsWith("gnueabi");
	public bool IsOSGlibc => (IsLinux || mOS.StartsWith("kfreebsd") || mOS.StartsWith("hurd")) && !IsAndroid && !IsMusl && (mEnvironment != "pauthtest");
	public bool IsMusl => mEnvironment.StartsWith("musl") || mEnvironment.StartsWith("ohos") || mOS.StartsWith("liteos");
	public bool IsAndroid => mEnvironment.StartsWith("android");

	/// Major and minor number at the end of a name such as macosx10.9. Missing ones are 0.
	static (int, int) GetVersion(StringView name)
	{
		int[2] numbers = .();
		int index = 0;
		bool started = false;
		for (let c in name.RawChars)
		{
			if (c.IsDigit)
			{
				started = true;
				numbers[index] = numbers[index] * 10 + (c - '0');
			}
			else if (started)
			{
				if ((c != '.') || (++index == 2))
					break;
			}
		}
		return (numbers[0], numbers[1]);
	}

	public int EnvironmentVersion => GetVersion(mEnvironment).0;

	public bool IsOSVersionLT(int major, int minor)
	{
		let version = GetVersion(mOS);
		return (version.0 < major) || ((version.0 == major) && (version.1 < minor));
	}

	public bool IsMacOSXVersionLT(int major, int minor)
	{
		var version = GetVersion(mOS);
		// Darwin 8 was OS X 10.4, and so on until macOS 11.
		if (mOS.StartsWith("darwin"))
		{
			if (version.0 == 0)
				version = (8, 0);
			version = (version.0 <= 19) ? (10, version.0 - 4) : (11 + version.0 - 20, 0);
		}
		else if (version.0 == 0)
			version = (10, 4);
		return (version.0 < major) || ((version.0 == major) && (version.1 < minor));
	}

	public bool IsAndroidVersionLT(int major)
	{
		// Without a version, any one from 9 up has to be supported.
		let version = GetVersion(mEnvironment).0;
		return IsAndroid && (version < major);
	}

	public bool HasDefaultEmulatedTLS => IsAndroidVersionLT(29) || IsCygwin || mOS.StartsWith("openbsd") || mEnvironment.StartsWith("ohos");
}
