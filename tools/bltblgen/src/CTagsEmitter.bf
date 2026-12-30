// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/utils/TableGen/CTagsEmitter.cpp
using System;
using System.Collections;
using BeefLLVM.Support;
using BeefLLVM.TableGen;

namespace bltblgen;

/// Writes an index of all classes and records for editors.
static class CTagsEmitter
{
	struct Tag : this(StringView mName, StringView mFile, int mLine);

	public static void Emit(RecordKeeper records, String os)
	{
		let sources = records.mDiag.mSourceMgr;
		let tags = scope List<Tag>();
		void Add(Record rec, SMLoc loc)
		{
			let buffer = sources.FindBuffer(loc);
			tags.Add(.(rec.Name, buffer.mName, buffer.GetLineNumber(loc.mPtr)));
		}
		for (let map in RecordMap[?](records.mClasses, records.mDefs))
		{
			for (let rec in map.Sorted)
			{
				Add(rec, rec.mLocs[0]);
				if ((map == records.mClasses) && (rec.mForwardLocs != null))
				{
					for (let loc in rec.mForwardLocs)
						Add(rec, loc);
				}
			}
		}
		tags.Sort(scope (a, b) =>
			{
				var order = StringView.Compare(a.mName, b.mName, false);
				if (order == 0)
					order = StringView.Compare(a.mFile, b.mFile, false);
				return (order != 0) ? order : (a.mLine <=> b.mLine);
			});
		os.Append("!_TAG_FILE_FORMAT\t1\t/original ctags format/\n!_TAG_FILE_SORTED\t1\t/0=unsorted, 1=sorted, 2=foldcase/\n");
		for (let tag in tags)
			os.AppendF($"{tag.mName}\t{tag.mFile}\t{tag.mLine}\n");
	}
}
