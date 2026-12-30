// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/AsmParser/SlotMapping.h and the entry points for parts of a module in llvm/lib/AsmParser/Parser.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.AsmParser;

/// What the numbers in the text of a module stand for, so that other text can refer to them.
class IRSlots
{
	public Module mModule;
	public Dictionary<uint64, GlobalValue> mGlobals = new .() ~ delete _;
	public Dictionary<uint64, MDNode> mNodes = new .() ~ delete _;
	public Dictionary<uint64, IRType> mTypes = new .() ~ delete _;
	/// Keyed by the names of the types themselves.
	public Dictionary<StringView, IRType> mNamedTypes = new .() ~ delete _;
}

extension LLParser
{
	/// Remembers the numbers once the module is complete. Replaced nodes were merged with equal ones.
	void SaveSlots(IRSlots slots, Dictionary<MDNode, MDNode> replaced)
	{
		slots.mModule = mModule;
		for (let entry in mNumberedGlobals)
			slots.mGlobals[entry.key] = entry.value;
		for (let entry in mNumberedNodes)
		{
			var node = entry.value.mNode;
			while (replaced.TryGetValue(node, let next))
				node = next;
			slots.mNodes[entry.key] = node;
		}
		for (let entry in mNumberedTypes)
			slots.mTypes[entry.key] = entry.value.mType;
		for (let entry in mNamedTypes)
		{
			if (entry.value.mType.mName != null)
				slots.mNamedTypes[entry.value.mType.mName] = entry.value.mType;
		}
	}

	/// A part of a module that is parsed on its own.
	public class Part
	{
		LLParser mParser ~ delete _;
		IRSlots mSlots;
		String mMessage = new .() ~ delete _;

		public this(StringView text, IRSlots slots)
		{
			mSlots = slots;
			mParser = new .(text, slots.mModule, mMessage);
			for (let entry in slots.mGlobals)
				mParser.mNumberedGlobals[entry.key] = entry.value;
			for (let entry in slots.mTypes)
				mParser.mNumberedTypes[entry.key] = .() { mType = entry.value, mPos = -1 };
			for (let entry in slots.mNamedTypes)
				mParser.mNamedTypes[entry.key] = .() { mType = entry.value, mPos = -1 };
			mParser.Next();
		}

		public bool Failed => mParser.mFailed;
		/// The message without the position, which is mErrorPos in the text.
		public StringView Message => mParser.mMessage;
		public int ErrorPos => mParser.mErrorPos;
		/// Where the first token starts that was not used.
		public int End => mParser.Pos;

		void AddNodes()
		{
			for (let entry in mSlots.mNodes)
				mParser.mNumberedNodes[entry.key] = new .() { mNode = entry.value, mPos = -1 };
		}

		/// Nothing that is not known already can be defined later.
		bool Finish()
		{
			if (!mParser.mFailed)
			{
				for (let entry in mParser.mForwardGlobals)
					mParser.Error(entry.value.mPos, scope $"use of undefined value '@{entry.key}'");
				for (let entry in mParser.mForwardGlobalIds)
					mParser.Error(entry.value.mPos, scope $"use of undefined value '@{entry.key}'");
				for (let entry in mParser.mNumberedNodes)
				{
					if (entry.value.mPos >= 0)
						mParser.Error(entry.value.mPos, scope $"use of undefined metadata '!{entry.key}'");
				}
				for (let entry in mParser.mNamedTypes)
				{
					if (entry.value.mPos >= 0)
						mParser.Error(entry.value.mPos, scope $"use of undefined type named '{entry.key}'");
				}
				for (let entry in mParser.mNumberedTypes)
				{
					if (entry.value.mPos >= 0)
						mParser.Error(entry.value.mPos, scope $"use of undefined type '%{entry.key}'");
				}
			}
			if (mParser.mFailed)
				mParser.Abandon();
			return !mParser.mFailed;
		}

		/// A constant with its type in front. Null after an error.
		public Constant ParseConstant(bool toEnd = true)
		{
			let value = mParser.ParseTypedConstant();
			if (toEnd && (mParser.Kind != .Eof))
				mParser.ErrorHere("expected end of string");
			return Finish() ? value : null;
		}

		/// Null after an error.
		public IRType ParseType()
		{
			let type = mParser.ParseType();
			return Finish() ? type : null;
		}

		/// A node written in place, like "!DIExpression()". Null after an error.
		public MDNode ParseNode(bool withReferences = true)
		{
			if (withReferences)
				AddNodes();
			let node = mParser.ParseNode();
			return Finish() ? Unique(node) : null;
		}

		/// Definitions like "!4 = !{!1}", which are added to the slots. Their numbers are appended to added.
		public bool ParseNodeDefinitions(List<uint64> added)
		{
			AddNodes();
			while (!mParser.mFailed && mParser.Eat('!'))
			{
				// ParseStandaloneMetadata starts at the exclamation mark.
				mParser.mLex.Rewind(.() { mPos = mParser.Pos - 1 });
				mParser.ParseStandaloneMetadata();
			}
			if (!mParser.mFailed && (mParser.Kind != .Eof))
				mParser.ErrorHere("expected a metadata node definition");
			if (!Finish())
				return false;
			for (let entry in mParser.mNumberedNodes)
			{
				if (mSlots.mNodes.ContainsKey(entry.key))
					continue;
				mSlots.mNodes[entry.key] = Unique(entry.value.mNode);
				added.Add(entry.key);
			}
			return true;
		}

		MDNode Unique(MDNode node) => node.mDistinct ? node : mSlots.mModule.mContext.UniqueNode(node);
	}
}
