// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/TableGen/JSONBackend.cpp, and of the output of llvm/lib/Support/JSON.cpp
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.TableGen;

/// Prints all records as JSON. The members of every object are ordered by name.
static class JSONBackend
{
	/// An object under construction: the text of the members by name.
	class Members
	{
		List<(String name, String text)> mList = new .() ~ { for (let member in _) { delete member.name; delete member.text; } delete _; };

		/// The text of a new member. The names have to differ.
		public String this[StringView name]
		{
			get
			{
				let text = new String();
				mList.Add((new .(name), text));
				return text;
			}
		}

		public override void ToString(String strBuffer)
		{
			mList.Sort(scope (a, b) => Record.CompareNames(a.name, b.name));
			strBuffer.Append('{');
			for (let member in mList)
			{
				if (@member.Index != 0)
					strBuffer.Append(',');
				Quote(strBuffer, member.name);
				strBuffer.Append(':');
				strBuffer.Append(member.text);
			}
			strBuffer.Append('}');
		}
	}

	static void Quote(String strBuffer, StringView text)
	{
		strBuffer.Append('"');
		for (let c in text.RawChars)
		{
			if (c >= ' ')
			{
				if ((c == '"') || (c == '\\'))
					strBuffer.Append('\\');
				strBuffer.Append(c);
				continue;
			}
			strBuffer.Append('\\');
			switch (c)
			{
			case '\t': strBuffer.Append('t');
			case '\n': strBuffer.Append('n');
			case '\r': strBuffer.Append('r');
			default:
				strBuffer.Append("u00");
				((uint8)c).ToString(strBuffer, "x2", null);
			}
		}
		strBuffer.Append('"');
	}

	static void QuoteUnquoted(String strBuffer, Init value) => Quote(strBuffer, value.AppendUnquoted(.. scope .()));

	/// Appends a value as a number, string or array if possible, and else as an object with a member "kind".
	static void Translate(String strBuffer, Init value)
	{
		void Elements(Span<Init> values)
		{
			strBuffer.Append('[');
			for (int i < values.Length)
			{
				if (i != 0)
					strBuffer.Append(',');
				Translate(strBuffer, values[i]);
			}
			strBuffer.Append(']');
		}
		switch (value.GetType())
		{
		case typeof(UnsetInit):
			strBuffer.Append("null");
			return;
		case typeof(BitInit), typeof(IntInit):
			value.ToString(strBuffer);
			return;
		case typeof(BitsInit):
			Elements(((BitsInit)value).Bits);
			return;
		case typeof(StringInit):
			Quote(strBuffer, ((StringInit)value).mValue);
			return;
		case typeof(ListInit):
			Elements(((ListInit)value).Elements);
			return;
		}
		let object = scope Members();
		Quote(object["printable"], value.ToString(.. scope .()));
		let kind = object["kind"];
		let reference = value as VarBitInit;
		if (let def = value as DefInit)
		{
			Quote(kind, "def");
			Quote(object["def"], def.mDef.Name);
		}
		else if (let variable = value as VarInit)
		{
			Quote(kind, "var");
			Quote(object["var"], variable.Name);
		}
		else if (let variable = reference?.mVar as VarInit)
		{
			Quote(kind, "varbit");
			Quote(object["var"], variable.Name);
			reference.mBit.ToString(object["index"]);
		}
		else if (let dag = value as DagInit)
		{
			Quote(kind, "dag");
			Translate(object["operator"], dag.Operator);
			if (dag.OperatorName != null)
				QuoteUnquoted(object["name"], dag.OperatorName);
			let args = object["args"];
			args.Append('[');
			for (int i < dag.Count)
			{
				args.Append((i != 0) ? ",[" : "[");
				Translate(args, dag.Args[i]);
				args.Append(',');
				if (let name = dag.ArgNames[i])
					QuoteUnquoted(args, name);
				else
					args.Append("null");
				args.Append(']');
			}
			args.Append(']');
		}
		else
			Quote(kind, "complex");
		object.ToString(strBuffer);
	}

	public static void Emit(RecordKeeper records, String output)
	{
		let root = scope Members();
		root["!tablegen_json_version"].Append('1');

		// Also a class without instances has a list.
		let instances = scope Dictionary<Record, String>();
		defer { for (let list in instances.Values) delete list; }
		for (let cls in records.mClasses.Sorted)
			instances.Add(cls, new .());

		let classes = scope List<Record>();
		for (let def in records.mDefs.Sorted)
		{
			let object = scope Members();
			let fields = object["!fields"];
			fields.Append('[');
			for (let field in def.mValues)
			{
				if (def.IsTemplateArg(field.mName))
					continue;
				let name = field.mName.AppendUnquoted(.. scope .());
				if (field.mKind == .NonconcreteOK)
				{
					if (!fields.EndsWith('['))
						fields.Append(',');
					Quote(fields, name);
				}
				Translate(object[name], field.mValue);
			}
			fields.Append(']');

			classes.Clear();
			def.GetSuperClasses(classes);
			let superClasses = object["!superclasses"];
			superClasses.Append('[');
			for (let cls in classes)
			{
				if (@cls.Index != 0)
					superClasses.Append(',');
				QuoteUnquoted(superClasses, cls.mName);
				let list = instances[cls];
				if (!list.IsEmpty)
					list.Append(',');
				Quote(list, def.Name);
			}
			superClasses.Append(']');

			Quote(object["!name"], def.Name);
			object["!anonymous"].Append(def.IsAnonymous ? "true" : "false");
			let locs = object["!locs"];
			locs.Append('[');
			for (let loc in def.mLocs)
			{
				if (@loc.Index != 0)
					locs.Append(',');
				Quote(locs, records.mDiag.mSourceMgr.AppendLocation(.. scope .(), loc));
			}
			locs.Append(']');
			object.ToString(root[def.Name]);
		}

		let instanceOf = scope Members();
		for (let entry in instances)
			instanceOf[entry.key.Name].AppendF("[{}]", entry.value);
		instanceOf.ToString(root["!instanceof"]);
		root.ToString(output);
		output.Append('\n');
	}
}
