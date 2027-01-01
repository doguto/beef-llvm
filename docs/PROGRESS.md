# 進捗

## 現在地

E2(x86-64 ELF のコード生成は DWARF のデバッグ情報も含めてほぼ揃い、i686、x32 と、Windows のアセンブリも出せる)、M7 と E3(`default<O1..O3,Os,Oz>` のパイプラインまで。ベクトル化を含む)

## 記録

- ツールチェーン構築、ワークスペース、テスト実行の土台。移植済みは `MathExtras` の一部のみ。
- M1: APInt と APFloat。`blfuzz` が生成した演算を本家 `opt -passes=instsimplify` で畳み込み、結果が一致することを
  `tests/fuzz-*.sh` で確認。未対応: `ppc_fp128` の演算、16進浮動小数リテラル(`0x1.8p3`)、IR に無い8bit以下の形式、例外フラグ。
- M2: IR のクラス群、DataLayout、IRBuilder、AsmWriter。API で組んだモジュール(`blfuzz irsample`)の出力が本家 `opt -S -passes=verify` の
  出力と一致することを `tests/ir-api.sh` で確認。DataLayout の名前付きアドレス空間とターゲット拡張型のサイズは未対応。
- M3: .ll の Lexer / Parser / AsmWriter、intrinsic の表(`lib/data/intrinsics.txt`、`scripts/gen/intrinsics.py` で生成)、AutoUpgrade。
  本家テスト約7,500ファイルを `bllc -emit-llvm` に通し、本家の出力と比べる(`tests/ir-text.sh`)。一致しないファイルは
  `tests/ir-text/*.txt` に全て載せてあり、リストと結果がずれるとテストが落ちる。更新は `scripts/compare-ir.py --update <リスト>`。
  - 未対応(エラーで止まる): モジュールサマリ(`^0 = ...`)。
  - 旧 intrinsic の更新は x86(`AutoUpgradeX86.bf`)、ARM / AArch64 / AMDGPU / NVVM / RISC-V / WebAssembly(`AutoUpgradeTargets.bf`)に対応。
    `nvvm.annotations`、ARC ランタイム、古いループのタグは `AutoUpgradeRuntime.bf`。x86 以外の本家テストはツールチェーンに無いので、
    自作の入力(`tests/auto-upgrade/`)を `opt` / `llvm-dis` と比べる(`tests/auto-upgrade.sh`)。
    古いループのタグと、アドレス空間をまたぐ bitcast は、入力を作れないため本家と照合していない。
  - 旧 intrinsic を更新したモジュールの Bitcode は、関数の VALUE_SYMTAB の並びだけが本家と違うことがある(消した名前がハッシュ表に残した跡を再現しない)。
  - データレイアウトの更新(`AutoUpgrade.UpgradeDataLayout`)は本家と同じく .ll では行わない。Bitcode の読み込みで使う。
- M4: DominatorTree、PostDominatorTree、LoopInfo、AnalysisManager、パイプライン構文(`bllc -passes=...`)。
  `print<domtree>` などの出力を本家と比べる(`tests/analyses.sh`)。支配木の差分更新(`CFGDiff.bf`、`DomTreeUpdater`)は子の順序も本家に合わせる。後のパスの結果がこの順序で変わるため。
  Verifier は `lib/src/IR/Verifier*.bf`。本家 `test/Verifier` の418入力全てで、受理・拒否と違反メッセージの列が `opt -passes=verify` と一致する
  (`tests/verifier.sh`)。`bllc` は読み込み後とパス実行後に検証し、`-disable-verify` で省ける。
  - メッセージに続く値の表示は本家より簡素。メタデータのノードは表示しない。
  - 本家の verifyCompileUnits(`llvm.dbg.cu` への登録漏れ)は、`opt` と同じく行わない。
- M6: MC 層(`lib/src/MC`、`lib/src/Target/X86/MCTargetDesc`)。命令・レジスタの表は `scripts/gen/x86.py` が本家の .td から生成する。
  21,390命令について乱数で作った約128万件を、本家 `llvm-mc` の逆アセンブルとアセンブルの両方向で照合(`tests/x86-encode.sh`)。
  本家の逆アセンブラ側の制限などで照合できないものは、理由つきで `tests/x86-encode.exceptions` に載せてある。
  オブジェクト出力は402本が `llvm-mc -filetype=obj` とバイト単位で一致(`tests/elf-object.sh`)。
  - COFF のオブジェクトは `tests/mc-windows.sh` が `llvm-mc` と比べる。未対応: Mach-O。
- M5 / E2: 命令選択からオブジェクト出力まで(`lib/src/CodeGen`、`lib/src/CodeGen/SelectionDAG`、`lib/src/Target/X86`)。`bllc` は既定でアセンブリを、
  `-filetype=obj` で ELF を出す。M5 の素朴な命令選択と RegAllocBasic は捨て、本家の -O2 と同じ流れに置き換えた:
  選択前の IR パス(CodeGenPrepare、AtomicExpand、ExpandMemCmp ほか)、SelectionDAG(構築、型と演算の合法化、DAGCombiner、x86 のロワリング、
  `bltblgen -gen-dag-isel` の表)、機械パス(スケジューラ、GreedyRA、MachineCSE、BranchFolder、x86 固有のものなど)、AsmPrinter。機械 IR(.mir)も読み書きする。
  - `tests/codegen.sh`: C / C++(例外処理を含む)から作ったプログラムと乱数プログラム(`scripts/random-ir.py`)の実行結果が `llc` と一致する。
    乱数プログラムは呼び出し側と呼ばれる側を `llc` / `bllc` で別々にコンパイルして全4通りを結合する。
  - `tests/assembly.sh`: 本家 `test/CodeGen/X86` のアセンブリを `llc` と比べる(`scripts/compare-assembly.py`、6本に1本)。開発時に全件を通し、
    x86-64 ELF の対象2,998本のうち2,943本が、コメントを除いて `llc` と1文字も違わない。
    この数字を測った時点での不一致の多くは、デバッグ情報(当時は未対応)と、`optnone` の関数(本家は別の命令選択器を使う)による。`-O0` の全件では2,995本のうち2,935本が一致。
  - `tests/objects.sh`: 同じファイルから作ったオブジェクトを `llc` とバイト単位で比べる(5本に1本)。開発時の全件では2,908本のうち2,760本が一致。
  - `tests/selection*.sh`、`tests/mir-passes*.sh` は、選択直後の機械命令と、機械パスごとの結果を本家と比べる。
  - SafeStack、スタックマップ / patchpoint / statepoint、GC のルート(shadow-stack、ocaml、erlang)、`!pcsections`、エミュレーション TLS も
    本家のテストで `llc` と一致する(`tests/codegen/x86-gc-stackmaps.txt`、`x86-fast-isel.txt`)。
  - 分割スタック、HiPE のプロローグ、2 GB 以上のスタックフレーム(RegScavenger)、暗黙の NULL チェック(`-enable-implicit-null-checks`)に対応。
  - AMX: タイルのレジスタ割り当てと構成の読み込み(最適化あり・なし)、タイルとベクトルの変換、タイルを使わないループへの展開(`-enable-x86-scalar-amx`)。
    本家 `CodeGen/X86/AMX` の全 RUN 行が `llc` と一致する(`tests/codegen/x86-amx.txt`。IPRA を使うものも含む)。
  - i686 と x32(`-mtriple=i686-*`、`x86_64-*-gnux32`): x87、MMX、各呼び出し規約、PIC、例外処理を含む。`tests/assembly.sh` が、本家の .ll を
    この2つに向けて `llc` と比べる。
  - Windows(MSVC、MinGW、Cygwin、Itanium、CoreCLR、UEFI)のアセンブリと COFF オブジェクトの出力: セクションと COMDAT、`.seh_*` の巻き戻し情報、
    Win64 と 32 bit の呼び出し規約(`vectorcall` を含む)、スタックの確保、TLS、Control Flow Guard、スタック保護、funclet 形式の例外処理(C++、SEH、`-EHa`、CoreCLR)。`tests/windows.sh` が、本家の Windows 用 RUN 行と、
    本家の .ll を Windows に向けたものを `llc` と比べる。unwind v2、import call optimization、hot patching、
    CodeView のデバッグ情報(FPO、型のハッシュを含む)にも対応。未対応(エラーで止まる): 32 bit の `__C_specific_handler`、`*-macho`。例外処理の前処理パスは `tests/passes-wineh.sh`、RUN 行は `tests/codegen-run-lines.sh`。
    Windows 用の `.s` も読める(`tests/mc-windows.sh`。`.cv_*` を含む。`-g` は未対応)。
  - SjLj 形式の例外処理(`-exception-model=sjlj`。x86-64、i686、x32)。`tests/sjlj-exceptions.sh`。
  - 未対応(エラーで止まる): 投機実行対策のうち LVI のロード、Darwin、
    medium コードモデルの一部。
  - `-O0` は本家と同じく FastISel、RegAllocFast を使う。ReplaceWithVeclib(`-vector-library`)、VLIW スケジューラもない。
  - `pr40730.ll` で、定数をシャッフルした結果を畳まず、命令が2つ多くなる。`half.ll` を AVX2 向けにすると、逆に本家が2つに分けるブレンドを1つにまとめる。
    どちらも原因は分かっていない
  - 本家の -O2 で既定では動かないパスとオプションも移植した: 全てのスケジューリング方針(`-misched=`、`-misched-postra`、`-post-RA-scheduler`、
    `-break-anti-dependencies=`)、早期 if 変換(`-x86-early-ifcvt`)、関数の切り出し(`-enable-machine-outliner`)、投機ロードの保護(SLH)、`callbr`、
    分岐の境界合わせ(`-x86-align-branch*`、`-x86-branches-within-32B-boundaries`)、
    プロファイルによる静的データの分割(`-partition-static-data-sections`)、`-addrsig`、`-limit-float-precision`、
    関数間のレジスタ割り当て(`-enable-ipra`)、Ext-TSP によるブロックの配置(`-enable-ext-tsp-block-placement`)、`-call-graph-section`、
    標本プロファイル用の識別子(`-enable-fs-discriminator`。プロファイルの読み込みはまだない)。切り出した関数の DISubprogram はまだない。
    対応するオプションと、まだ受け付けないものは `tests/codegen/x86-options.txt`(本家テストの全 RUN 行)に載っている
  - `-print-after=<パス>`、`-print-after-all`、`-print-before*` は本家と同じ形で機械 IR を表示する。開発時に `CodeGen/X86` の .ll 全件で
    パスごとの表示、約248万個を `llc` と比べ、違いはデバッグ情報(当時は未対応)を持つ62ファイルだけだった
- E2: デバッグ情報(`lib/src/CodeGen/AsmPrinter`、`lib/src/CodeGen/LiveDebugValues`、`lib/src/CodeGen/SelectionDAG/*Debug.bf`、`lib/src/MC/MCDwarfLine.bf`)。
  行番号表、型・関数・変数の DIE、範囲と位置のリスト、索引(`.debug_names`、Apple 形式、gnu_pubnames)、分割 DWARF、DWARF 2〜5。変数の位置は
  AssignmentTracking、選択、各機械パス、LiveDebugVariables、LiveDebugValues(InstrRef と VarLoc の両方)を通して追う。
  `tests/debug-info.sh` は、本家 `test/DebugInfo` の全ての .ll を x86-64 Linux 向けにし、-O2 と -O0 のアセンブリとオブジェクトを `llc` と比べる。
  X86 と Generic は、`-accel-tables=Dwarf`(2本に1本)、DWARF 5 の分割 DWARF(2本に1本)、DWARF 3 で `-debugger-tune=sce`(3本に1本)でも比べる。RUN 行の `llc` のオプションは `debug-info-runs.txt` で比べる。一致しないファイルは `tests/codegen/debug-info*.txt` に載せてある。
  - 疑似プローブ(`.pseudo_probe`、`.pseudo_probe_desc`)と、ブロックごとのセクション(`-basic-block-sections`、`-split-machine-functions`)にも対応。
    1つのセクションに関数が3つ以上あるときの `.pseudo_probe` の順序は、本家では実行のたびに変わるので、一致しないことがある。
  - 未対応(エラーで止まる): `DW_OP_LLVM_implicit_pointer`(本家も落ちる)、
    `-split-dwarf-output`(分割 DWARF は1つのオブジェクトに出す)。
  - 照合していない: Mach-O の DWARF。CodeView は `tests/windows.sh` が、本家 `test/DebugInfo/COFF` の全ての .ll で比べる。
- アセンブリのコメント(シャッフルの内容、定数、ブロック、スピル、`-show-mc-encoding`)は `llc` と同じ形で既定で出る。`-asm-verbose=0` で消える。
  `tests/codegen/x86-intel.txt` は、本家 `test/CodeGen/X86` の12本に1本を Intel 構文とコメントつきで `llc` の出力と文字単位で比べる。
- アセンブラ(`lib/src/MC/MCParser`、`lib/src/Target/X86/AsmParser`)。`bllc input.s` が AT&T 構文を読み、`-filetype=asm|obj` で出す。
  照合表は本家の AsmMatcher の表から `scripts/gen/x86.py` が作る(`lib/data/x86-asm-matcher.txt`)。`tests/assembler.sh` は、乱数の命令約64,000行、
  ディレクティブ・マクロ・エラーの手書き5本、本家 `llc` の出力(CodeGen/X86 の24本に1本)で、`llvm-mc` と出力のバイト列とエラーの行が一致することを見る。
  - 本家は自分が表示する `vcmpeqbf16` の形を読めないが、こちらは両方の形を読む。
  - Intel 構文: 出力は `-x86-asm-syntax=intel` か `-output-asm-variant=1`、入力は `-x86-asm-syntax=intel`、`.intel_syntax`、`inteldialect` の
    インラインアセンブリ。`tests/assembler.sh` が、乱数の命令約64,000行と手書きの2本で、両構文の表示・コメント・符号・エラーの文面を `llvm-mc` と比べる。
  - `tests/mc.sh`: 本家 `test/MC/{ELF,AsmParser,X86}` の x86-64 ELF 向けの RUN 行772本を `llvm-mc` と比べる(出力、エラーの行)。708本が一致。
    残りは `tests/assembler/mc.txt` にあり、多くは下の未対応の機能による。`common-error3.s` では本家が異常終了し、こちらはエラーを出す。
    MASM(`llvm-ml`)と、フロントエンドが識別子を解決する Microsoft 形式のインラインアセンブリは未対応。
  - `.code16`、`.code16gcc`、`.code32`、`.code64`: 命令の照合・符号化・表示・詰め物が各モードに従う。出力形式は対象のトリプルに従う。
    本家 `test/MC/X86` の全ファイルの先頭にこれらを付けたものも開発時に `llvm-mc` と比べ、違いは当時未対応だった機能だけ。
    本家が32ビットモードで受け付けて REX.W なしの誤った符号を出す命令(`cvtsi2ssq` など)はエラーにする。
  - 未対応: `.cv_*`、`.seh_*`。
- E1: Bitcode の読み書き(`lib/src/Bitstream`、`lib/src/Bitcode`)。`bllc` は入力の先頭を見て .bc と .ll を判別し、`-emit-bc` で書き出す。
  書いたバイト列を `llvm-as` / `opt` と、読んだ結果の表示を `llvm-dis` と比べる(`tests/bitcode*.sh`、一致しないものは `tests/bitcode/*.txt`)。
  SYMTAB ブロックは出力しない。モジュール要約、複数モジュールのファイル、型付きポインタなど古い形式のレコードはエラーにする。
  壊れた入力は `scripts/fuzz-bc.py` で試す
- E2: TableGen の言語(`lib/src/TableGen`)と `bltblgen`。`-print-records`、`-dump-json`、`-print-detailed-records`、`-print-sets`、`-print-enums` がある。
  本家 `test/TableGen` の全ファイルと、全25ターゲットの .td で、標準出力・メッセージ・終了コードが `llvm-tblgen` と一致する(`tests/tablegen*.sh`)。
  `-print-detailed-records` の末尾にある本家のメモリ使用量は出力しない。
  - バックエンド(`tools/bltblgen/src`)は `-gen-register-info`、`-gen-asm-writer`、`-gen-subtarget`、`-gen-target-features`、`-gen-instr-info`、
    `-gen-dag-isel`(命令選択のテーブル)、`-gen-callingconv`、`-gen-emitter`、`-gen-sd-node-info`、
    `-gen-disassembler`、`-gen-asm-matcher`、`-gen-fast-isel`、`-gen-global-isel`、`-gen-global-isel-combiner`、`-gen-register-bank`、`-gen-pseudo-lowering`、
    `-gen-compress-inst-emitter`、`-gen-macro-fusion-pred`、`-gen-dfa-packetizer`、`-gen-automata`、`-gen-searchable-tables`、
    `-gen-x86-mnemonic-tables`、`-gen-x86-instr-mapping`、`-gen-x86-fold-tables`、
    `-gen-opt-parser-defs`、`-gen-opt-rst`、`-gen-ctags`、`-gen-instr-docs`、`-gen-exegesis`、`-gen-vt`、`-gen-target-library-info`、`-gen-attrs`、
    `-gen-arm-target-def`、`-gen-riscv-target-def`、`-gen-intrinsic-enums`、`-gen-intrinsic-impl`、`-gen-runtime-libcalls`、
    `-gen-directive-decl`、`-gen-directive-impl`、`-gen-dxil-operation`。これで本家 `llvm-tblgen` の `-gen-*` は全て揃った。
    命令選択のパターン(`CodeGenDAGPatterns`: 型推論、断片の展開、可換・結合による変形、命令のフラグの推定)も読む。
    全25ターゲットと、これらを使う `test/TableGen` のファイルで `llvm-tblgen` と一致する(`tests/tablegen-*.sh`)。
- E4(途中): ELF のオブジェクトとアーカイブ、DWARF の読み取り(`lib/src/Object`、`lib/src/DebugInfo/DWARF`)と、
  `blreadobj`、`blnm`、`blsize`、`blobjdump`、`bldwarfdump`。`llc` が作ったオブジェクトなどについて、本家の同名のツールと出力を比べる
  (`tests/readobj.sh`、`tests/binutils.sh`、`tests/dwarfdump.sh`)。
  - 未対応: zlib / zstd の圧縮、`-C`(デマングル)、COFF / Mach-O / Wasm / XCOFF、`blreadobj` の JSON 出力、`blobjdump` の逆アセンブル、
    `bldwarfdump` の `--statistics` と `--manually-generate-unit-index`。`blnm` の出力3件と `--verify` の1件は、不一致の原因が分かっていない
  - ProfileData と ORC JIT は未着手
- M7(途中): 共有の解析(ValueTracking、InstructionSimplify、ConstantFolding、AssumptionCache、TargetLibraryInfo、DemandedBits、
  BasicAA / TBAA / ScopedNoAlias、MemorySSA、MemoryDependenceAnalysis ほか)と、次のパス。
  結果は `tests/passes/*.txt` に、本家と一致しない入力だけを並べる
  - `instsimplify`、`dce`、`adce`、`bdce`、`sccp`、`early-cse`、`mem2reg`、`sroa`、`gvn`、`memcpyopt`、`dse`、`instcombine`、
    `simplifycfg`、`reassociate`
  - `loop-simplify`、`lcssa`、`licm`、`break-crit-edges`、`mergereturn`、`reg2mem`、`add-discriminators`
  - ScalarEvolution(`print<scalar-evolution>` と `verify<scalar-evolution>`)と、それを使う `loop-deletion`、`loop-rotate`、`indvars`、
    `loop-unroll`、`loop-unroll-full`、`loop-idiom`、`print<hash-recognize>`。未移植: ScalarEvolutionDivision、
    最適化の remark、`verify<scalar-evolution>` の一部の検査。
    x86 とターゲット指定なし以外は費用が分からず、エラーになる入力がある
  - `LICM/AMDGPU/buffer-rsrc-ptrs.ll` では、添字がポインタより狭い場合の範囲を本家より広く見積もる(意図した違い)。
    `LoopVectorize/X86/int128_no_gather.ll` の不一致は、標準エラー出力に出る `+mpx` の警告だけによる。本家の出力が実行ごとに変わるファイルは、リストの `varies` に書く
  - `loop-reduce`、`loop-term-fold`、`select-optimize`(`tests/passes-loop-reduce.sh`)。`-lsr-*` などの本家のオプションも受け付ける。
    `loop-reduce` はデバッグレコードの救済(SCEV から式を作り直す)を含む。`select-optimize` の remark はない。
    命令選択の前には、本家と同じく `loop-reduce` だけが既定で動く。`select-optimize` は `-disable-select-optimize=false` のときだけ動き、`loop-term-fold` は x86 では動かない。
    `bllc -isel-ir` は命令選択に渡る IR を表示する。`tests/selection-whole.sh` はループと選択命令のテストを丸ごと渡し、選択後の機械 IR を `llc` と比べる。
    全ファイルの照合は `scripts/compare-selection.py tests/codegen/x86-whole.txt`(約4分)で、37,717関数中32,315が一致した。残りの多くは旧 intrinsic の更新が未対応なもの
  - `scripts/fuzz-loops.py` は乱数で作ったループにパイプラインを掛け、本家の出力と比べる
  - `simplifycfg` は本家の全オプションに対応し、費用は `TargetTransformInfo`(`lib/src/Analysis`)で見積もる。x86-64 の `print<cost-model>` を
    `scripts/compare-costs.py` で本家と比べた。見積もれない命令とほかのターゲットの費用が必要な入力は、対象を示すエラーになる
  - `scripts/fuzz-passes.py` は乱数で作ったモジュールにパスを掛け、本家の出力と比べる
  - `instcombine` はライブラリ関数の変形(SimplifyLibCalls)と x86 の intrinsic の変形を含む。ほかのターゲットの intrinsic の変形、
    ヒープの熱さを渡す `operator new` への変形はない
  - 各ターゲットの intrinsic の定数畳み込みがなく、`gvn` と `early-cse<memssa>` の不一致の多くはこれによる
- E2: GlobalISel(`-global-isel`、`-global-isel-abort=0|1|2`)。`lib/src/CodeGen/GlobalISel` と `lib/src/Target/X86/GISel`。規則の表は `scripts/gen/x86_globalisel.py` が作る。
  `tests/globalisel.sh` が、本家 `CodeGen/X86/GlobalISel` の各段の MIR と出力を `llc` と比べ(294件一致、1件未対応)、C のプログラム13本と乱数の関数を実行する。
  - 移植した範囲で扱えない関数は、本家と同じく SelectionDAG に戻る。x86 が使わない Localizer、LoadStoreOpt、InlineAsmLowering は未移植。
  - `no-ret-in-x87-reg.ll` の3つめの float は本家が誤った値を返すので、わざと SelectionDAG に戻す。`pow.ll` の定数も本家の誤りで、合わせていない。
- E3(途中): IPO と `default<O1..O3,Os,Oz>`。比べる入力は `tests/passes-ipo.sh` と `tests/passes-o2.sh` のリストにある
  - モジュールのパス: `globaldce`、`constmerge`、`strip*`、`elim-avail-extern`、`forceattrs`、`inferattrs`、`internalize`、
    `annotation2metadata`、`globalopt`、`ipsccp`(FunctionSpecialization を含む)、`called-value-propagation`、`deadargelim`、`always-inline`
  - LazyCallGraph とその更新、CGSCC のパスマネージャ、`function-attrs`、`argpromotion`、InlineCost、`inline`、`module-inline`、GlobalsModRef
  - 関数とループのパス: `jump-threading`、`correlated-propagation`、`tailcallelim`、`simple-loop-unswitch`、`loop-simplifycfg`、
    `loop-instsimplify`、`libcalls-shrinkwrap`、`speculative-execution`、`float2int`、`div-rem-pairs`、`mldst-motion`、`lower-expect`、
    `callsite-splitting`、`aggressive-instcombine`、`move-auto-init`、`constraint-elimination`、`loop-sink`、`loop-load-elim`、
    `loop-distribute`、`loop-versioning`、`vector-combine`、LoopAccessAnalysis
  - ベクトル化: `loop-vectorize`(VPlan)、`slp-vectorizer`、`load-store-vectorizer`、`inject-tli-mappings`。既定のパイプラインに入り、照合も入れたまま行う。
    `tests/passes-loop-vectorize*.sh`、`passes-slp-vectorizer.sh`、`passes-load-store-vectorizer.sh`、`passes-default*.sh`。
    乱数で作ったループは `scripts/fuzz-vectorizer.py` が `opt` と比べ、実行もする。未対応(エラーで止まる): スケーラブルベクトル、外側のループ、
    histogram、EVL による tail folding、SLP のストライド付きとインターリーブのアクセス、x86 以外の費用。remark と VPlan の表示はない
  - 未移植のパスのうちコルーチン、OpenMP、`alloc-token`、`rel-lookup-table-converter`、`chr` は、仕事がないことを確かめて通り過ぎ、あればエラーになる
  - 未対応: remark、memprof の情報に従うインライン化、`cg-profile` の間接呼び出し、`constraint-elimination` の再現用モジュール、
    x86 以外の費用、VP と `loop.dependence` のマスクの費用
  - 乱数で作った入力の照合(ベクトル化を移植する前に、それを外した `default<O1>`、`<O2>`、`<O3>`): `fuzz-passes.py` の種 4001〜6500 と
    `fuzz-loops.py` の種 3501〜6000 は、5000入力とも本家と同じ
  - 既知の不一致: 乱数で作ったループの1つ(`fuzz-loops.py` の種 1233、`default<O3>`)で、`instcombine` の途中で使った名前の数が違い、
    `loop-unroll` の付ける番号がずれる。原因は分かっていない。LoopPeel が支配木を直す順は本家ではポインタの値で決まり、再現できない
