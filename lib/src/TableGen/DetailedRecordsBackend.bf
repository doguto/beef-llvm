// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/DetailedRecordsBackend.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// Prints all variables, classes and records with their locations. The section on upstream's memory use is left out.
static class DetailedRecordsBackend
{
	public static void Emit(RecordKeeper records, String output)
	{
		output.AppendF("DETAILED RECORDS for file {}\n", records.mInputName);

		void Heading(StringView title, int count)
			=> output.AppendF("\n-------------------- {} ({}) --------------------\n", title, count);
		void Location(SMLoc loc)
		{
			output.Append('|');
			records.mDiag.mSourceMgr.AppendLocation(output, loc);
			output.Append('|');
		}
		void Field(RecordVal* field)
		{
			output.Append("    ");
			field.ToString(output);
			output.Append("  ");
			Location(field.mLoc);
			output.Append('\n');
		}
		void SuperClasses(Record rec)
		{
			let classes = rec.GetSuperClasses(.. scope .());
			output.Append(classes.IsEmpty ? "  Superclasses: (none)" : "  Superclasses:");
			for (let cls in classes)
			{
				let isDirect = rec.HasDirectSuperClass(cls);
				output.Append(isDirect ? " " : " (");
				cls.mName.AppendUnquoted(output);
				if (!isDirect)
					output.Append(')');
			}
			output.Append('\n');
		}
		void Fields(Record rec)
		{
			output.Append(rec.mValues.IsEmpty ? "  Fields: (none)\n" : "  Fields:\n");
			for (var field in ref rec.mValues)
			{
				if (!rec.IsTemplateArg(field.mName))
					Field(&field);
			}
		}

		let globals = records.GetGlobals(.. scope .());
		Heading("Global Variables", globals.Count);
		output.Append('\n');
		for (let global in globals)
			output.AppendF("{} = {}\n", global.name, global.value);

		let classes = records.mClasses.Sorted;
		Heading("Classes", classes.Length);
		for (let cls in classes)
		{
			output.AppendF("\n{}  ", cls.Name);
			Location(cls.mLocs[0]);
			output.Append(cls.mTemplateArgs.IsEmpty ? "\n  Template args: (none)\n" : "\n  Template args:\n");
			for (let arg in cls.mTemplateArgs)
				Field(cls.GetValue(arg));
			SuperClasses(cls);
			Fields(cls);
		}

		let defs = records.mDefs.Sorted;
		Heading("Records", defs.Length);
		for (let def in defs)
		{
			output.AppendF("\n{}  ", def.Name.IsEmpty ? "\"\"" : def.Name);
			Location(def.mLocs[0]);
			output.Append('\n');
			if (def.mLocs.Count > 1)
			{
				// The outermost 'defm' comes last in the list.
				output.Append("  Defm sequence:");
				for (int i = def.mLocs.Count - 1; i >= 0; i--)
				{
					output.Append(' ');
					Location(def.mLocs[i]);
				}
				output.Append('\n');
			}
			SuperClasses(def);
			Fields(def);
		}
	}
}
