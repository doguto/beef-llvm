# beef-llvm

LLVM 22.1.8 の Beef への移植。マイルストーンは `docs/PLAN.md`、現在地は `docs/PROGRESS.md`。

## コマンド

- `scripts/setup.sh`: 固定版のツールチェーンを `.toolchain/` に構築(初回は約2分)
- `scripts/test.sh`: Release ビルド、単体テスト、`tests/**/*.sh`
- `scripts/beef.sh <BeefBuild の引数>`
- `scripts/usage.sh`: Claude の週次使用率、5時間使用率、週次リセット時刻

## 構成

- `lib/src/<本家のディレクトリ名>/`: 移植本体。`llvm/lib/IR/Verifier.cpp` は `lib/src/IR/Verifier.bf`
- `tools/bllc/`: ドライバ。`tools/bltblgen/`: `llvm-tblgen` にあたるもの
- `tests/`: 1ファイル1テストのシェルスクリプト。`$BLLC` が成果物、`$ORACLE` が本家バイナリの場所
- `.toolchain/llvm-project/`: 移植元のソースと本家テスト

## 規約

- 移植元を読んでから書く。ファイル先頭に `// Port of <本家のパス>` を付ける
- 新しいソースには `scripts/license-headers.py` でライセンス表記を付ける(`tests/license.sh` が確認する)。
  移植元に LLVM 以外の著作権表示があれば、全文をファイルに残し、README の「ライセンス」に書く
- 本体から LLVM のライブラリやバイナリを呼ばない。使ってよいのはテストの照合だけ
- 未対応の入力は、対象を示すエラーで落とす。黙って誤った出力をしない
- テストを通すために期待値を弱めたり、テストを消したりしない
- `scripts/test.sh` が通った状態だけをコミットする
- 区切りごとに `docs/PROGRESS.md` の「現在地」を更新する。実行していない検証を済みと書かない
