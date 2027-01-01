// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/ProfileData/Coverage/CoverageMappingReader.cpp
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.Object;
using BeefLLVM.ProfileData;
using BeefLLVM.Support;

namespace BeefLLVM.ProfileData.Coverage;

/// Reads the sections of object files that map regions of the source code to counters, and files with only these sections.
class CoverageMappingReader
{
	/// The start of a file for tests: "llvmcovm"
	const uint64 cTestingMagic = 0x6d766f636d766c6c;
	/// The first version has the text "testdata" as its number.
	const uint64 cTestingVersion1 = 0x6174616474736574, cTestingVersion2 = 1;
	const int cHeaderSize = 16;
	/// In the versions as they are in the files, which are one less than their names
	const uint32 cHashedNames = 1, cSeparateFunctions = 3, cRelativeFiles = 5, cLastVersion = 6;
	const uint64 cNoUInt32 = uint32.MaxValue, cNoInt16 = int16.MaxValue;

	public struct Function
	{
		public StringView mName;
		public uint64 mHash;
		public Span<uint8> mMapping;
		public int mFirstFile, mFiles;
	}

	/// The contents of one object file
	public class Part
	{
		public List<StringView> mFiles = new .() ~ delete _;
		public List<Function> mFunctions = new .() ~ delete _;
	}

	/// The numbers in the order in which they are in the data
	struct Cursor
	{
		public Span<uint8> mData;

		public bool IsEmpty => mData.IsEmpty;
	}

	/// What the sections of an object file have in common
	struct Layout
	{
		public int mWordSize;
		public bool mIsLE;

		public uint64 Load(uint8* data, int size)
		{
			uint64 value = 0;
			for (int i < size)
				value |= (uint64)data[i] << (mIsLE ? i * 8 : (size - 1 - i) * 8);
			return value;
		}
	}

	TextArena mText;
	StringView mArch, mCompilationDir;
	String mError;
	public List<Part> mParts = new .() ~ DeleteContainerAndItems!(_);
	public List<Span<uint8>> mBuildIds = new .() ~ delete _;
	/// Whether it failed because there are no such sections
	public bool mHasNoData;

	public this(TextArena text, StringView arch, StringView compilationDir, String error)
	{
		mText = text;
		mArch = arch;
		mCompilationDir = compilationDir;
		mError = error;
	}

	bool Fail(StringView message)
	{
		mError.Append(message);
		return false;
	}

	bool Malformed(StringView detail)
	{
		mError.Append("malformed coverage data: ", detail);
		return false;
	}

	bool ReadNumber(ref Cursor cursor, out uint64 value)
	{
		value = 0;
		if (cursor.IsEmpty)
			return Fail("truncated coverage data");
		int shift = 0;
		for (int i < cursor.mData.Length)
		{
			let byte = cursor.mData[i];
			if (shift < 64)
				value |= (uint64)(byte & 0x7F) << shift;
			shift += 7;
			if (byte < 0x80)
			{
				cursor.mData.RemoveFromStart(i + 1);
				return true;
			}
		}
		return Malformed("the size of ULEB128 is too big");
	}

	bool ReadBelow(ref Cursor cursor, uint64 limit, out uint64 value)
	{
		if (!ReadNumber(ref cursor, out value))
			return false;
		return (value < limit) || Malformed("the value of ULEB128 is greater than or equal to MaxPlus1");
	}

	bool ReadSize(ref Cursor cursor, out int value)
	{
		value = 0;
		if (!ReadNumber(ref cursor, let number))
			return false;
		if (number > (uint64)cursor.mData.Length)
			return Malformed("the value of ULEB128 is too big");
		value = (.)number;
		return true;
	}

	bool ReadString(ref Cursor cursor, out StringView text)
	{
		text = default;
		if (!ReadSize(ref cursor, let length))
			return false;
		text = .((char8*)cursor.mData.Ptr, length);
		cursor.mData.RemoveFromStart(length);
		return true;
	}

	bool ReadFiles(Span<uint8> data, uint32 version, List<StringView> files)
	{
		var cursor = Cursor() { mData = data };
		if (!ReadSize(ref cursor, let count))
			return false;
		if (count == 0)
			return Malformed("number of filenames is zero");
		if (version < cSeparateFunctions)
			return ReadFileNames(ref cursor, version, count, files);
		if (!ReadNumber(ref cursor, let uncompressedSize))
			return false;
		if (!ReadSize(ref cursor, let compressedSize))
			return false;
		if (compressedSize == 0)
			return ReadFileNames(ref cursor, version, count, files);
		let names = scope List<uint8>();
		if ((uncompressedSize > int32.MaxValue) || (Inflate.Zlib(cursor.mData.Slice(0, compressedSize), (.)uncompressedSize, names) case .Err))
			return Fail("failed to decompress coverage data (zlib)");
		cursor.mData = names;
		return ReadFileNames(ref cursor, version, count, files);
	}

	bool ReadFileNames(ref Cursor cursor, uint32 version, int count, List<StringView> files)
	{
		StringView directory = default;
		let path = scope String();
		for (int i < count)
		{
			if (!ReadString(ref cursor, let name))
				return false;
			if (version < cRelativeFiles)
			{
				files.Add(mText.Own(name));
				continue;
			}
			// The first one is the working directory of the compiler.
			if ((i == 0) || name.StartsWith('/'))
			{
				files.Add(mText.Own(name));
				if (i == 0)
					directory = files.Back;
				continue;
			}
			path.Set(mCompilationDir.IsEmpty ? directory : mCompilationDir);
			SysPath.Append(path, name);
			SysPath.RemoveDots(path);
			files.Add(mText.Own(path));
		}
		return true;
	}

	/// Whether a mapping stands for an unused function: one region without a counter.
	bool IsDummy(uint64 hash, Span<uint8> mapping, out bool result)
	{
		result = false;
		if (hash != 0)
			return true;
		var cursor = Cursor() { mData = mapping };
		if (!ReadSize(ref cursor, let files))
			return false;
		if (files != 1)
			return true;
		if (!ReadBelow(ref cursor, cNoUInt32, ?))
			return false;
		if (!ReadSize(ref cursor, let expressions))
			return false;
		if (expressions != 0)
			return true;
		if (!ReadSize(ref cursor, let regions))
			return false;
		if (regions != 1)
			return true;
		if (!ReadBelow(ref cursor, cNoUInt32, let encoded))
			return false;
		result = (encoded & 3) == 0;
		return true;
	}

	/// Joins the sections of one object file.
	class PartReader
	{
		struct FileRange
		{
			public int mFirst, mCount;
		}

		CoverageMappingReader mReader;
		Layout mLayout;
		Part mPart;
		InstrProfSymtab mSymbols = new .() ~ delete _;
		Span<uint8> mNames;
		uint64 mNamesAddress;
		uint32 mVersion;
		/// The functions so far, by the hash or the address of their name
		Dictionary<uint64, int> mByName = new .() ~ delete _;
		/// By the hash of the encoded names
		Dictionary<uint64, FileRange> mRanges = new .() ~ delete _;

		public this(CoverageMappingReader reader, Layout layout, Part part, Span<uint8> names, uint64 namesAddress)
		{
			mReader = reader;
			mLayout = layout;
			mPart = part;
			mNames = names;
			mNamesAddress = namesAddress;
		}

		bool Fail(InstrProfError error, StringView detail)
		{
			error.GetText(detail, mReader.mError);
			return false;
		}

		public bool Read(Span<uint8> mapping, Span<uint8> functions)
		{
			if (mapping.Length < cHeaderSize)
				return mReader.Malformed("coverage mapping header section is larger than buffer size");
			mVersion = (.)mLayout.Load(mapping.Ptr + 12, 4);
			if (mVersion > cLastVersion)
				return mReader.Fail("unsupported coverage format version");
			if (mVersion >= cHashedNames)
			{
				let detail = scope String();
				let error = mSymbols.AddEncodedNames(mNames, false, detail);
				if (error != .Success)
					return Fail(error, detail);
			}
			for (int offset = 0; offset < mapping.Length;)
			{
				if (!ReadUnit(mapping, ref offset))
					return false;
			}
			if (mVersion < cSeparateFunctions)
				return true;
			// Each record has its mapping after it.
			for (int offset = 0; offset < functions.Length;)
			{
				if (functions.Length - offset < 28)
					return mReader.Malformed("coverage mapping data is larger than buffer size");
				let record = functions.Ptr + offset;
				let size = (int)mLayout.Load(record + 8, 4);
				let files = mLayout.Load(record + 20, 8);
				if (!mRanges.TryGetValue(files, let range))
					return mReader.Malformed(scope $"no filename found for function with hash=0x{files:X}");
				if (range.mCount > 0)
				{
					if (size > functions.Length - offset - 28)
						return mReader.Malformed("coverage mapping data is larger than buffer size");
					if (!AddFunction(mLayout.Load(record, 8), default, mLayout.Load(record + 12, 8), functions.Slice(offset + 28, size), range))
						return false;
				}
				offset = Math.Align(offset + 28 + size, 8);
			}
			return true;
		}

		/// A header with the files of a translation unit and, in old versions, its functions
		bool ReadUnit(Span<uint8> data, ref int offset)
		{
			if (data.Length - offset < cHeaderSize)
				return mReader.Malformed("coverage mapping header section is larger than buffer size");
			let recordCount = (int)mLayout.Load(data.Ptr + offset, 4), filesSize = (int)mLayout.Load(data.Ptr + offset + 4, 4);
			let mappingSize = (int)mLayout.Load(data.Ptr + offset + 8, 4);
			let recordSize = (mVersion < cHashedNames) ? mLayout.mWordSize + 16 : 20;
			offset += cHeaderSize;
			let records = offset;
			if (mVersion < cSeparateFunctions)
				offset += recordCount * recordSize;
			else if (recordCount != 0)
				offset += recordCount * 28;
			if (offset + filesSize > data.Length)
				return mReader.Malformed("filenames section is larger than buffer size");
			let encoded = data.Slice(offset, filesSize);
			var range = FileRange() { mFirst = mPart.mFiles.Count };
			if (!mReader.ReadFiles(encoded, mVersion, mPart.mFiles))
				return false;
			range.mCount = mPart.mFiles.Count - range.mFirst;
			offset += filesSize;
			if (mVersion >= cSeparateFunctions)
			{
				let hash = InstrProfFormat.Hash(.((char8*)encoded.Ptr, encoded.Length));
				if (mRanges.TryGetValue(hash, var known))
				{
					// Two units with the same encoded files. They still differ if relative names have different meanings; then none is right.
					bool isSame = known.mCount == range.mCount;
					for (int i < isSame ? known.mCount : 0)
						isSame &= mPart.mFiles[known.mFirst + i] == mPart.mFiles[range.mFirst + i];
					if (!isSame)
					{
						known.mCount = 0;
						mRanges[hash] = known;
					}
				}
				else
					mRanges.Add(hash, range);
				if (mappingSize != 0)
					return mReader.Malformed("coverage mapping size is not zero");
			}
			if (offset + mappingSize > data.Length)
				return mReader.Malformed("function records section is larger than buffer size");
			if (mVersion < cSeparateFunctions)
			{
				var mapping = data.Slice(offset, mappingSize);
				for (int i < recordCount)
				{
					var record = data.Ptr + records + i * recordSize;
					let nameSize = (mVersion < cHashedNames) ? mLayout.mWordSize : 8;
					let name = mLayout.Load(record, nameSize);
					record += nameSize;
					StringView text = default;
					if (mVersion < cHashedNames)
					{
						let length = mLayout.Load(record, 4);
						if ((name >= mNamesAddress) && (name - mNamesAddress + length <= (uint64)mNames.Length))
							text = .((char8*)mNames.Ptr + (int)(name - mNamesAddress), (int)length);
						record += 4;
					}
					let size = (int)mLayout.Load(record, 4);
					if (size > mapping.Length)
						return mReader.Malformed("next mapping buffer is larger than buffer size");
					if (!AddFunction(name, text, mLayout.Load(record + 4, 8), mapping.Slice(0, size), range))
						return false;
					mapping.RemoveFromStart(size);
				}
			}
			offset = Math.Align(offset + mappingSize, 8);
			return true;
		}

		bool AddFunction(uint64 name, StringView text, uint64 hash, Span<uint8> mapping, FileRange range)
		{
			Function result;
			result.mName = text;
			result.mHash = hash;
			result.mMapping = mapping;
			result.mFirstFile = range.mFirst;
			result.mFiles = range.mCount;
			if (!mByName.TryGetValue(name, let index))
			{
				mByName.Add(name, mPart.mFunctions.Count);
				if (mVersion >= cHashedNames)
					result.mName = mReader.mText.Own(mSymbols.GetName(name));
				if (result.mName.IsEmpty)
					return Fail(.Malformed, "function name is empty");
				mPart.mFunctions.Add(result);
				return true;
			}
			// Another unit may know more about an inline function than the one where it was unused.
			let old = mPart.mFunctions[index];
			if (!mReader.IsDummy(old.mHash, old.mMapping, let isOldDummy))
				return false;
			if (!isOldDummy)
				return true;
			if (!mReader.IsDummy(hash, mapping, let isNewDummy))
				return false;
			if (!isNewDummy)
			{
				result.mName = old.mName;
				mPart.mFunctions[index] = result;
			}
			return true;
		}
	}

	bool AddPart(Layout layout, Span<uint8> names, uint64 namesAddress, Span<uint8> mapping, Span<uint8> functions)
	{
		let part = new Part();
		mParts.Add(part);
		return scope PartReader(this, layout, part, names, namesAddress).Read(mapping, functions);
	}

	/// The offset is that in the file, which is aligned in memory.
	bool SkipPadding(ref Cursor cursor, uint8* start)
	{
		let padding = -(cursor.mData.Ptr - start) & 7;
		if (cursor.mData.Length < padding)
			return Malformed("insufficient padding");
		cursor.mData.RemoveFromStart(padding);
		return true;
	}

	bool ReadTestingFormat(Span<uint8> data)
	{
		let layout = Layout() { mWordSize = 8, mIsLE = true };
		var cursor = Cursor() { mData = data };
		cursor.mData.RemoveFromStart(8);
		if (cursor.mData.Length < 8)
			return Malformed("the size of data is too small");
		let formatVersion = layout.Load(cursor.mData.Ptr, 8);
		cursor.mData.RemoveFromStart(8);
		if (!ReadNumber(ref cursor, let namesSize))
			return false;
		if (!ReadNumber(ref cursor, let address))
			return false;
		if (namesSize > (uint64)cursor.mData.Length)
			return Malformed("the size of ProfileNames is too big");
		let names = cursor.mData.Slice(0, (.)namesSize);
		cursor.mData.RemoveFromStart((.)namesSize);
		uint64 mappingSize = 0;
		if (formatVersion == cTestingVersion2)
		{
			if (!ReadNumber(ref cursor, out mappingSize))
				return false;
			if (mappingSize < cHeaderSize)
				return Malformed("the size of CoverageMapping is teoo small");
		}
		else if (formatVersion != cTestingVersion1)
			return Fail("unsupported coverage format version");
		if (!SkipPadding(ref cursor, data.Ptr))
			return false;
		if (cursor.mData.Length < cHeaderSize)
			return Malformed("coverage mapping header section is larger than data size");
		let version = layout.Load(cursor.mData.Ptr + 12, 4);
		if (formatVersion == cTestingVersion1)
			mappingSize = (version < cSeparateFunctions) ? (.)cursor.mData.Length : cHeaderSize + layout.Load(cursor.mData.Ptr + 4, 4);
		let mapping = cursor.mData.Slice(0, (.)Math.Min(mappingSize, (.)cursor.mData.Length));
		cursor.mData.RemoveFromStart(mapping.Length);
		if (version >= cSeparateFunctions)
		{
			if (!SkipPadding(ref cursor, data.Ptr))
				return false;
		}
		else if (!cursor.IsEmpty)
			return Malformed("data is not empty");
		return AddPart(layout, names, address, mapping, cursor.mData);
	}

	/// False if a name cannot be read.
	bool FindSections(ELFObjectFile object, StringView name, List<ELFSection> found)
	{
		if (!(object.mELF.Sections() case .Ok(let sections)))
			return Fail("the sections cannot be read");
		for (let section in sections)
		{
			switch (object.mELF.SectionName(section))
			{
			case .Err(let error): return Fail(error);
			case .Ok(let text):
				if (text == name)
					found.Add(section);
			}
		}
		return true;
	}

	bool NoData()
	{
		mHasNoData = true;
		return Fail("no coverage data found");
	}

	bool ReadObject(ELFObjectFile object)
	{
		let elf = object.mELF;
		if (!mArch.IsEmpty)
		{
			var wanted = mArch;
			if (wanted.Contains('-'))
				wanted = wanted.Substring(0, wanted.IndexOf('-'));
			if (wanted == "amd64")
				wanted = "x86_64";
			if (wanted != object.ArchName)
				return Fail("No object file for requested architecture");
		}
		let sections = scope List<ELFSection>();
		if (!FindSections(object, "__llvm_prf_names", sections))
			return false;
		sections.RemoveAll(scope (section) => section.mSize == 0);
		if ((sections.Count != 1) && !FindSections(object, "__llvm_covnames", sections..Clear()))
			return false;
		if (sections.IsEmpty)
			return NoData();
		if (sections.Count != 1)
			return Malformed("the size of coverage mapping section is not one");
		mixin Contents(ELFSection section)
		{
			Span<uint8> bytes;
			switch (object.SectionContents(section))
			{
			case .Err(let error): return Fail(error);
			case .Ok(out bytes):
			}
			bytes
		}
		let names = Contents!(sections[0]);
		let namesAddress = sections[0].mAddr;
		if (!FindSections(object, "__llvm_covmap", sections..Clear()))
			return false;
		if (sections.IsEmpty)
			return NoData();
		if (sections.Count != 1)
			return Malformed("the size of name section is not one");
		let mapping = Contents!(sections[0]);
		if (!FindSections(object, "__llvm_covfun", sections..Clear()))
			return false;
		// There can be one section for each function that several units have.
		let functions = scope List<uint8>();
		for (let section in sections)
		{
			functions.AddRange(Contents!(section));
			functions.Resize(Math.Align(functions.Count, 8));
		}
		let owned = mText.Bytes(functions.Count);
		functions.CopyTo(owned);
		FindBuildId(elf);
		return AddPart(.() { mWordSize = elf.WordSize, mIsLE = elf.mIsLE }, names, namesAddress, mapping, owned);
	}

	void FindBuildId(ELFFile elf)
	{
		if (!(elf.Segments() case .Ok(let segments)))
			return;
		let layout = Layout() { mIsLE = elf.mIsLE };
		for (let segment in segments)
		{
			if (segment.mType != ELF.PT_NOTE)
				continue;
			if (!(elf.SegmentContents(segment) case .Ok(var notes)))
				continue;
			let alignment = (segment.mAlign == 8) ? 8 : 4;
			while (notes.Length >= 12)
			{
				let nameSize = (int)layout.Load(notes.Ptr, 4), size = (int)layout.Load(notes.Ptr + 4, 4);
				let start = Math.Align(12 + nameSize, alignment);
				if (start + size > notes.Length)
					break;
				if ((layout.Load(notes.Ptr + 8, 4) == 3) && (size > 0) && (nameSize == 4) && (StringView((char8*)notes.Ptr + 12, 4) == "GNU\0"))
				{
					mBuildIds.Add(notes.Slice(start, size));
					return;
				}
				notes.RemoveFromStart(Math.Min(Math.Align(start + size, alignment), notes.Length));
			}
		}
	}

	/// What the result refers to is in the data or in the arena. A failure appends to the error.
	public bool Read(Span<uint8> data, StringView name)
	{
		var littleEndian = Layout() { mIsLE = true };
		if ((data.Length > 8) && (littleEndian.Load(data.Ptr, 8) == cTestingMagic))
			return ReadTestingFormat(data);
		let binary = Binary.Create(data, name, mError);
		if (binary == null)
			return false;
		defer delete binary;
		if (binary.mObject != null)
			return ReadObject(binary.mObject);
		let archive = binary.mArchive;
		switch (archive.First())
		{
		case .Err(let error): return Fail(error);
		case .Ok(var child):
			while (child.HasValue)
			{
				StringView memberName;
				switch (archive.Member(child.Value, out memberName))
				{
				case .Err(let error): return Fail(error);
				case .Ok(var member):
					if (((int)(void*)member.Ptr & 7) != 0)
					{
						let copy = mText.Bytes(member.Length);
						member.CopyTo(copy);
						member = copy;
					}
					if (!Read(member, memberName))
						return false;
				}
				switch (archive.Next(child.Value))
				{
				case .Err(let error): return Fail(error);
				case .Ok(let next): child = next;
				}
			}
		}
		return true;
	}

	bool DecodeCounter(uint64 encoded, List<CounterExpression> expressions, out Counter counter)
	{
		counter = default;
		let tag = encoded & 3;
		if (tag == 0)
			return true;
		counter.mId = (.)(encoded >> 2);
		if (tag == 1)
		{
			counter.mKind = .Value;
			return true;
		}
		// The kind of an expression is at its uses.
		if (counter.mId >= (uint32)expressions.Count)
			return Malformed("counter expression is invalid");
		counter.mKind = .Expression;
		expressions[counter.mId].mIsSum = tag == 3;
		return true;
	}

	bool ReadCounter(ref Cursor cursor, List<CounterExpression> expressions, out Counter counter)
	{
		counter = default;
		return ReadBelow(ref cursor, cNoUInt32, let encoded) && DecodeCounter(encoded, expressions, out counter);
	}

	bool ReadRegion(ref Cursor cursor, CoverageMappingRecord record, CoverageRegion region)
	{
		if (!ReadBelow(ref cursor, cNoUInt32, let encoded))
			return false;
		if ((encoded & 3) != 0)
		{
			if (!DecodeCounter(encoded, record.mExpressions, out region.mCounter))
				return false;
		}
		else if ((encoded & 4) != 0)
		{
			region.mKind = .Expansion;
			region.mExpandedFile = (.)(encoded >> 3);
			if (region.mExpandedFile >= (uint32)record.mFiles.Count)
				return Malformed("ExpandedFileID is invalid");
		}
		else
		{
			if (((encoded >> 3) > (uint64)CoverageRegion.Kind.MCDCBranch) || ((encoded >> 3) == (uint64)CoverageRegion.Kind.Expansion) ||
				((encoded >> 3) == (uint64)CoverageRegion.Kind.Gap))
				return Malformed("region kind is incorrect");
			region.mKind = (.)(encoded >> 3);
			if (region.IsBranch)
			{
				if (!ReadCounter(ref cursor, record.mExpressions, out region.mCounter) || !ReadCounter(ref cursor, record.mExpressions, out region.mFalseCounter))
					return false;
			}
			if (region.mKind == .MCDCBranch)
			{
				if (!ReadBelow(ref cursor, cNoInt16, let id))
					return false;
				if (!ReadBelow(ref cursor, cNoInt16, let nextIfTrue))
					return false;
				if (!ReadBelow(ref cursor, cNoInt16, let nextIfFalse))
					return false;
				if (id == 0)
					return Malformed("MCDCConditionID shouldn't be zero");
				region.mCondition = (int)id - 1;
				region.mNext = .((int)nextIfFalse - 1, (int)nextIfTrue - 1);
			}
			else if (region.mKind == .MCDCDecision)
			{
				if (!ReadBelow(ref cursor, cNoUInt32, let index))
					return false;
				if (!ReadBelow(ref cursor, cNoInt16, let conditions))
					return false;
				region.mBitmapIndex = (.)index;
				region.mConditions = (.)conditions;
			}
		}
		return true;
	}

	bool ReadRegions(ref Cursor cursor, CoverageMappingRecord record, int file)
	{
		if (!ReadSize(ref cursor, let count))
			return false;
		uint32 line = 0;
		for (int i < count)
		{
			let region = new CoverageRegion();
			record.mRegions.Add(region);
			region.mFile = (.)file;
			if (!ReadRegion(ref cursor, record, region))
				return false;
			if (!ReadBelow(ref cursor, cNoUInt32, let lineDelta))
				return false;
			if (!ReadNumber(ref cursor, var startColumn))
				return false;
			if (startColumn > uint32.MaxValue)
				return Malformed("start column is too big");
			if (!ReadBelow(ref cursor, cNoUInt32, let lines))
				return false;
			if (!ReadBelow(ref cursor, cNoUInt32, var endColumn))
				return false;
			line &+= (.)lineDelta;
			if ((endColumn & 0x80000000) != 0)
			{
				region.mKind = .Gap;
				endColumn &= 0x7FFFFFFF;
			}
			// Without columns, whole lines are meant.
			if ((startColumn == 0) && (endColumn == 0))
			{
				startColumn = 1;
				endColumn = uint32.MaxValue;
			}
			region.mStart = ((uint64)line << 32) | startColumn;
			region.mEnd = ((uint64)(line &+ (uint32)lines) << 32) | endColumn;
			if (region.mStart > region.mEnd)
				return Malformed("counter mapping region locations are incorrect");
		}
		return true;
	}

	/// Decodes the mapping of a function.
	public bool ReadFunction(Part part, Function fn, CoverageMappingRecord record)
	{
		record.mName = fn.mName;
		record.mHash = fn.mHash;
		var cursor = Cursor() { mData = fn.mMapping };
		if (!ReadSize(ref cursor, let fileCount))
			return false;
		for (int i < fileCount)
		{
			if (!ReadBelow(ref cursor, (.)fn.mFiles, let index))
				return false;
			record.mFiles.Add(part.mFiles[fn.mFirstFile + (int)index]);
		}
		if (!ReadSize(ref cursor, let expressionCount))
			return false;
		record.mExpressions.Resize(expressionCount);
		for (int i < expressionCount)
		{
			if (!ReadCounter(ref cursor, record.mExpressions, let left))
				return false;
			if (!ReadCounter(ref cursor, record.mExpressions, let right))
				return false;
			record.mExpressions[i].mLeft = left;
			record.mExpressions[i].mRight = right;
		}
		for (int i < fileCount)
		{
			if (!ReadRegions(ref cursor, record, i))
				return false;
		}
		// An expansion has the counter of the first region in the expanded file, which can be an expansion itself.
		let expansions = scope CoverageRegion[fileCount];
		for (bool hasChanged = true; hasChanged;)
		{
			hasChanged = false;
			for (let region in record.mRegions)
			{
				if (region.mKind == .Expansion)
					expansions[region.mExpandedFile] = region;
			}
			for (let region in record.mRegions)
			{
				let expansion = expansions[region.mFile];
				if (expansion == null)
					continue;
				if (expansion.mCounter != region.mCounter)
				{
					expansion.mCounter = region.mCounter;
					hasChanged = true;
				}
				expansions[region.mFile] = null;
			}
		}
		return true;
	}
}
