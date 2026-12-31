# 進捗

## 現在地

M7(最適化パス)、E2(TableGen のバックエンド、SelectionDAG)。M5 の残りは記録を参照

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
  `print<domtree>` などの出力を本家と比べる(`tests/analyses.sh`)。支配木の差分更新は未移植で、辺が変わったら作り直す。
  Verifier は `lib/src/IR/Verifier*.bf`。本家 `test/Verifier` の418入力全てで、受理・拒否と違反メッセージの列が `opt -passes=verify` と一致する
  (`tests/verifier.sh`)。`bllc` は読み込み後とパス実行後に検証し、`-disable-verify` で省ける。
  - メッセージに続く値の表示は本家より簡素。メタデータのノードは表示しない。
  - 本家の verifyCompileUnits(`llvm.dbg.cu` への登録漏れ)は、`opt` と同じく行わない。
- M6: MC 層(`lib/src/MC`、`lib/src/Target/X86/MCTargetDesc`)。命令・レジスタの表は `scripts/gen/x86.py` が本家の .td から生成する。
  21,390命令について乱数で作った約128万件を、本家 `llvm-mc` の逆アセンブルとアセンブルの両方向で照合(`tests/x86-encode.sh`)。
  本家の逆アセンブラ側の制限などで照合できないものは、理由つきで `tests/x86-encode.exceptions` に載せてある。
  オブジェクト出力は402本が `llvm-mc -filetype=obj` とバイト単位で一致(`tests/elf-object.sh`)。
  - 未対応: 16/32ビットモード、DWARF の行番号表、Mach-O / COFF、`.reloc`、`.symver`、サブセクション。
- M5: 命令選択からオブジェクト出力まで(`lib/src/CodeGen`、`lib/src/Target/X86/X86ISel*.bf`)。`bllc` は既定でアセンブリを、
  `-filetype=obj` で ELF を出す。命令選択は IR を1命令ずつ機械命令に置き換える素朴なもので、ベクトルは要素ごとに計算する。
  レジスタ割り当ては生存区間と干渉による基本方式(RegAllocBasic)で、コピーの合体つき。
  - `tests/codegen.sh`: C / C++(例外処理を含む)から作った8本と乱数プログラム(`scripts/random-ir.py`)の実行結果が `llc` と一致する。乱数プログラムは
    呼び出し側と呼ばれる側を `llc` / `bllc` で別々にコンパイルして全4通りを結合するので、ABI の互換性も見ている。開発時に600シードで一致。
  - 本家 `test/CodeGen/X86` の約5,000ファイルを通し、コンパイルできないものを理由の種類つきで `tests/codegen/x86.txt` に載せてある。
    このテストは最後までコンパイルできることだけを見る。生成コードの内容は比べていない。
  - インラインアセンブリ(`X86ISelInlineAsm.bf`、`X86AsmPrinterInlineAsm.bf`)とモジュールアセンブリ、asm goto(`callbr`)、条件フラグ出力(`=@cc`)に対応。
    `tests/codegen/inline-asm*.ll` の実行結果が `llc` と一致する。YMM / ZMM / マスクレジスタのオペランドは開発時に手元で一致を確認し、
    テストに入れたのは AVX の分だけ(AVX-512 は CPU に依存するため)。
    未対応は、x87 / MMX のオペランド、上位8ビットレジスタ(`ah` など)、`xmm16` 以降の指名、巻き戻しを起こす asm。
  - 未対応: funclet 形式の例外処理、musttail、x86 固有の intrinsic、AVX の 256 ビット以上の引数、
    64ビットを超える半端な幅の整数のベクトル、32ビット x86、Windows / Darwin、C / fast / cold / SysV 以外の呼び出し規約、デバッグ情報の出力。
- アセンブリのコメント(シャッフルの内容、定数、ブロック、スピル、`-show-mc-encoding`)は `llc` と同じ形で既定で出る。`-asm-verbose=0` で消える。
  `tests/codegen/x86-intel.txt` は、本家 `test/CodeGen/X86` の12本に1本を Intel 構文とコメントつきで `llc` の出力と文字単位で比べる。
  移植していない `-loop-reduce` と `-select-optimize` は `llc` の側で切っている。
- アセンブラ(`lib/src/MC/MCParser`、`lib/src/Target/X86/AsmParser`)。`bllc input.s` が AT&T 構文を読み、`-filetype=asm|obj` で出す。
  照合表は本家の AsmMatcher の表から `scripts/gen/x86.py` が作る(`lib/data/x86-asm-matcher.txt`)。`tests/assembler.sh` は、乱数の命令約64,000行、
  ディレクティブ・マクロ・エラーの手書き5本、本家 `llc` の出力(CodeGen/X86 の24本に1本)で、`llvm-mc` と出力のバイト列とエラーの行が一致することを見る。
  - 本家は自分が表示する `vcmpeqbf16` の形を読めないが、こちらは両方の形を読む。
  - Intel 構文: 出力は `-x86-asm-syntax=intel` か `-output-asm-variant=1`、入力は `-x86-asm-syntax=intel`、`.intel_syntax`、`inteldialect` の
    インラインアセンブリ。`tests/assembler.sh` が、乱数の命令約64,000行と手書きの2本で、両構文の表示・コメント・符号・エラーの文面を `llvm-mc` と比べる。
    本家 `test/MC/X86` の Intel 構文のファイル(64ビット ELF 向け)は開発時に手元で照合し、違いは COFF 用の `@IMGREL` だけ。
    MASM(`llvm-ml`)と、フロントエンドが識別子を解決する Microsoft 形式のインラインアセンブリは未対応。
  - 未対応: `.code16` / `.code32`、`.nops`、番号つきの `.file` / `.loc`、`.debug_frame`、`.symver`、サブセクション、`.cv_*`、`.seh_*`。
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
  - `loop-simplify`、`lcssa`、`licm`、`break-crit-edges`、`mergereturn`
  - ScalarEvolution(`print<scalar-evolution>` と `verify<scalar-evolution>`)と、それを使う `loop-deletion`、`loop-rotate`、`indvars`、
    `loop-unroll`、`loop-unroll-full`、`loop-idiom`、`print<hash-recognize>`。未移植: ScalarEvolutionDivision / Normalization、述語付きの展開、
    LoopStrengthReduce 用の展開、最適化の remark、`simple-loop-unswitch`、`loop-simplifycfg`、`print<block-freq>`、`verify<scalar-evolution>` の一部の検査。
    x86 とターゲット指定なし以外は費用が分からず、エラーになる入力がある
  - `LICM/AMDGPU/buffer-rsrc-ptrs.ll` では、添字がポインタより狭い場合の範囲を本家より広く見積もる(意図した違い)。
    `LoopVectorize/X86/int128_no_gather.ll` の不一致は原因が分かっていない。本家の出力が実行ごとに変わるファイルは、リストの `varies` に書く
  - `scripts/fuzz-loops.py` は乱数で作ったループにパイプラインを掛け、本家の出力と比べる
  - `simplifycfg` は本家の全オプションに対応し、費用は `TargetTransformInfo`(`lib/src/Analysis`)で見積もる。x86-64 の `print<cost-model>` を
    `scripts/compare-costs.py` で本家と比べた。見積もれない命令とほかのターゲットの費用が必要な入力は、対象を示すエラーになる
  - `scripts/fuzz-passes.py` は乱数で作ったモジュールにパスを掛け、本家の出力と比べる
  - `instcombine` はライブラリ関数の変形(SimplifyLibCalls)と x86 の intrinsic の変形を含む。ほかのターゲットの intrinsic の変形、
    ヒープの熱さを渡す `operator new` への変形はない。旧 x86 intrinsic の更新が未対応なので、それを使う入力はエラーになる
  - 各ターゲットの intrinsic の定数畳み込みがなく、`gvn` と `early-cse<memssa>` の不一致の多くはこれによる
