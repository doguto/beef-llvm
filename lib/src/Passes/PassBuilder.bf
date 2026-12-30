// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Passes/{PassBuilder.cpp,PassRegistry.def}
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Scalar;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Passes;

/// Builds pipelines from text such as "function(mem2reg,print<domtree>)".
class PassBuilder
{
	StringView mText;
	String mError;

	/// A command line option for AnalysisManager.SetFlag.
	public static bool IsFlag(StringView name)
	{
		for (let flag in AAEvaluator.cFlags)
		{
			if (flag == name)
				return true;
		}
		for (let flag in CostModelPrinterPass.cFlags)
		{
			if (flag == name)
				return true;
		}
		var options = SimplifyCFGOptions();
		return options.ApplyFlag(name);
	}

	/// Function passes by name. The text between angle brackets is passed as options.
	static FunctionPass CreateFunctionPass(StringView name, StringView options)
	{
		switch (name)
		{
		case "print":
			switch (options)
			{
			case "domtree": return new PrintAnalysisPass<DominatorTree>("DominatorTree for function: ", "");
			case "postdomtree": return new PrintAnalysisPass<PostDominatorTree>("PostDominatorTree for function: ", "");
			case "loops": return new PrintAnalysisPass<LoopInfo>("Loop info for function '", "':");
			case "cost-model": return new CostModelPrinterPass();
			default: return null;
			}
		case "require":
			switch (options)
			{
			case "aa": return new RequireAnalysisPass<AAResults>();
			case "domtree": return new RequireAnalysisPass<DominatorTree>();
			case "postdomtree": return new RequireAnalysisPass<PostDominatorTree>();
			case "loops": return new RequireAnalysisPass<LoopInfo>();
			default: return null;
			}
		case "aa-eval": return new AAEvaluator();
		case "break-crit-edges": return new BreakCriticalEdgesPass();
		case "adce": return new ADCEPass();
		case "bdce": return new BDCEPass();
		case "sccp": return new SCCPPass();
		// The variant with MemorySSA is not there yet.
		case "early-cse": return options.IsEmpty ? new EarlyCSEPass() : null;
		case "dce": return new DCEPass();
		case "instsimplify": return new InstSimplifyPass();
		case "lcssa": return new LCSSAPass();
		case "loop-simplify": return new LoopSimplifyPass();
		case "mem2reg": return new PromotePass();
		case "mergereturn": return new UnifyFunctionExitNodesPass();
		case "reassociate": return new ReassociatePass();
		case "simplifycfg":
			SimplifyCFGOptions simplifyOptions = .();
			for (let option in options.Split(';', .RemoveEmptyEntries))
			{
				if (!SimplifyCFGPass.ParseOption(option, ref simplifyOptions))
					return null;
			}
			return new SimplifyCFGPass(simplifyOptions);
		case "sroa":
			switch (options)
			{
			case "", "modify-cfg": return new SROAPass(false);
			case "preserve-cfg": return new SROAPass(true);
			default: return null;
			}
		default: return null;
		}
	}

	static LoopPass CreateLoopPass(StringView name, StringView options)
	{
		switch (name)
		{
		case "no-op-loop": return new NoOpLoopPass();
		default: return null;
		}
	}

	static ModulePass CreateModulePass(StringView name, StringView options)
	{
		if (name == "verify")
			return new VerifierPass();
		return null;
	}

	/// On failure, error describes the problem.
	public static Result<ModulePassManager> Parse(StringView text, String error)
	{
		let builder = scope PassBuilder();
		builder.mText = text;
		builder.mError = error;
		let manager = new ModulePassManager();
		if (!builder.ParseModulePasses(manager) || !builder.mText.IsEmpty)
		{
			if (error.IsEmpty)
				error.AppendF($"invalid pipeline '{text}'");
			delete manager;
			return .Err;
		}
		return manager;
	}

	bool Eat(char8 c)
	{
		if (!mText.StartsWith(c))
			return false;
		mText.RemoveFromStart(1);
		return true;
	}

	/// Reads name<options>.
	void ParseName(out StringView name, out StringView options)
	{
		int length = 0;
		while ((length < mText.Length) && (mText[length] != ',') && (mText[length] != '(') && (mText[length] != ')') && (mText[length] != '<'))
			length++;
		name = mText.Substring(0, length);
		mText.RemoveFromStart(length);
		options = default;
		if (!Eat('<'))
			return;
		int depth = 1;
		length = 0;
		while (length < mText.Length)
		{
			if (mText[length] == '<')
				depth++;
			else if ((mText[length] == '>') && (--depth == 0))
				break;
			length++;
		}
		options = mText.Substring(0, length);
		mText.RemoveFromStart(Math.Min(length + 1, mText.Length));
	}

	bool ParseModulePasses(ModulePassManager manager)
	{
		// A pipeline that starts with a function pass is wrapped as a whole, so each function sees all of it.
		let start = mText;
		ParseName(let first, let firstOptions);
		mText = start;
		if ((first == "loop") || (first == "loop-mssa"))
			return ParseNestedFunction(manager);
		if (let pass = CreateLoopPass(first, firstOptions))
		{
			delete pass;
			let passes = new LoopPassManager();
			manager.mPasses.Add(new FunctionToModuleAdaptor(new FunctionToLoopAdaptor(passes)));
			return ParseLoopPasses(passes);
		}
		if ((first != "module") && (first != "function"))
		{
			let pass = CreateFunctionPass(first, firstOptions);
			if (pass != null)
			{
				delete pass;
				return ParseNestedFunction(manager);
			}
		}
		repeat
		{
			ParseName(let name, let options);
			if (name == "module")
			{
				if (!Eat('(') || !ParseModulePasses(manager) || !Eat(')'))
					return false;
			}
			else if (name == "function")
			{
				if (!Eat('(') || !ParseNestedFunction(manager) || !Eat(')'))
					return false;
			}
			else
			{
				let pass = CreateModulePass(name, options);
				if (pass != null)
					manager.mPasses.Add(pass);
				else if (let nested = CreateFunctionPass(name, options))
					manager.mPasses.Add(new FunctionToModuleAdaptor(nested));
				else
					return Unknown(name);
			}
		}
		while (Eat(','));
		return true;
	}

	bool ParseNestedFunction(ModulePassManager manager)
	{
		let passes = new FunctionPassManager();
		manager.mPasses.Add(new FunctionToModuleAdaptor(passes));
		return ParseFunctionPasses(passes);
	}

	bool ParseFunctionPasses(FunctionPassManager manager)
	{
		repeat
		{
			ParseName(let name, let options);
			if (name == "function")
			{
				if (!Eat('(') || !ParseFunctionPasses(manager) || !Eat(')'))
					return false;
				continue;
			}
			if ((name == "loop") || (name == "loop-mssa"))
			{
				let passes = new LoopPassManager();
				manager.mPasses.Add(new FunctionToLoopAdaptor(passes));
				if (!Eat('(') || !ParseLoopPasses(passes) || !Eat(')'))
					return false;
				continue;
			}
			if (let loopPass = CreateLoopPass(name, options))
			{
				manager.mPasses.Add(new FunctionToLoopAdaptor(loopPass));
				continue;
			}
			let pass = CreateFunctionPass(name, options);
			if (pass == null)
				return Unknown(name);
			manager.mPasses.Add(pass);
		}
		while (Eat(','));
		return true;
	}

	bool ParseLoopPasses(LoopPassManager manager)
	{
		repeat
		{
			ParseName(let name, let options);
			if (name == "loop")
			{
				if (!Eat('(') || !ParseLoopPasses(manager) || !Eat(')'))
					return false;
				continue;
			}
			let pass = CreateLoopPass(name, options);
			if (pass == null)
				return Unknown(name);
			manager.mPasses.Add(pass);
		}
		while (Eat(','));
		return true;
	}

	bool Unknown(StringView name)
	{
		if (mError.IsEmpty)
			mError.AppendF($"pass '{name}' is not supported yet");
		return false;
	}
}
