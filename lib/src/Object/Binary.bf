// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Object/Binary.cpp
using System;

namespace BeefLLVM.Object;

/// A file that the tools can read: either an ELF file or an archive.
class Binary
{
	public ELFObjectFile mObject ~ delete _;
	public Archive mArchive ~ delete _;

	/// Null for a failure, which appends to error. The data and the name have to outlive the result.
	public static Binary Create(Span<uint8> data, StringView name, String error)
	{
		let magic = FileMagic.Identify(data);
		let binary = new Binary();
		if (magic == .Archive)
			binary.mArchive = Archive.Create(data, name, error);
		else if (!magic.IsELF)
			magic.AppendError(error);
		else
		{
			binary.mObject = ELFObjectFile.Create(data, name, error);
			if ((binary.mObject != null) && (binary.mObject.InitContent() case .Err(let reason)))
			{
				error.Append(reason);
				DeleteAndNullify!(binary.mObject);
			}
		}
		if ((binary.mObject != null) || (binary.mArchive != null))
			return binary;
		delete binary;
		return null;
	}
}

extension Archive
{
	/// Goes through the members that are object files until visit returns false. Members that cannot be read go to
	/// fail; those that are no object files at all are left out. The error is about the archive itself.
	public Result<void, StringView> ForEachObject(delegate bool(ELFObjectFile object) visit, delegate void(Child child, StringView error) fail)
	{
		for (var child = Try!(First()); child != null; child = Try!(Next(child.Value)))
		{
			Span<uint8> data;
			StringView name;
			switch (Member(child.Value, out name))
			{
			case .Err(let error):
				fail(child.Value, error);
				continue;
			case .Ok(out data):
			}
			let error = scope:: String();
			error.Clear();
			let binary = Binary.Create(data, name, error);
			if (binary == null)
			{
				if (error != FileMagic.cInvalidFileType)
					fail(child.Value, error);
				continue;
			}
			let goesOn = (binary.mObject == null) || visit(binary.mObject);
			delete binary;
			if (!goesOn)
				break;
		}
		return .Ok;
	}
}
