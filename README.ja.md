<p align="center"><img src="web/logo.svg" width="64" alt="LeanDuet"></p>
<h1 align="center">LeanDuet</h1>
<p align="center"><a href="https://github.com/Liangebra/leanduet/actions/workflows/ci.yml"><img alt="Tests" src="https://img.shields.io/github/actions/workflow/status/Liangebra/leanduet/ci.yml?branch=main&style=flat-square"></a> <a href="LICENSE"><img alt="MIT" src="https://img.shields.io/badge/license-MIT-blue?style=flat-square"></a></p>
<p align="center"><a href="README.md">English</a> · <a href="README.zh-CN.md">简体中文</a> · <a href="README.ja.md">日本語</a></p>

<p align="center">Lean のための双方向数学言語コンパイラと証明エディター。</p>
<p align="center"><a href="https://liangebra.github.io/leanduet/">エディターを試す</a> · <a href="https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1">ダウンロード</a> · <a href="docs/RESEARCH.md">研究資料</a> · <a href="https://liangebra.github.io/leanduet/community.html#ja">コミュニティ</a> · <a href="https://github.com/Liangebra/leanduet/discussions">Discussions</a></p>

ソースから信頼できるプロジェクトを開く · `python cli.py open PATH` · [CLI / npm / PyPI](https://github.com/Liangebra/leanduet/blob/main/docs/PACKAGES.md) · [Workspace](https://github.com/Liangebra/leanduet/blob/main/docs/FILE_WORKSPACE.md)

---

[研究プレビュー版 v0.1.0-alpha.1](https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1) · [ポータブル ZIP](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.zip) · [SHA-256](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.sha256) · [導入手順と Docker](docs/DISTRIBUTION.md)

チェックサムを確認して展開し、Windows では `start.bat`、macOS・Linux では `sh start.sh` を実行して http://127.0.0.1:8765 を開きます。証明の検査には Lean が必要です。自動翻訳の結果は手作業で確認してください。

[Orbit 129 実験データを別途ダウンロード](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/LeanDuet_Orbit129_main_66ce066.zip)。4 件の証明から抽出した証拠、依存関係の記録、再現用スクリプトを収録しています。

### 2 分で証明を試す

[オンラインエディター](https://liangebra.github.io/leanduet/)でエクスプローラーを開き、**ガイド付き証明を試す** を選択してください。中国語の短い場合分けの証明を編集し、AI なしで Lean の候補を生成できます。Lean による検証はローカル版で行います。位相数学や RH の事例は[研究プレビューガイド](docs/RESEARCH_PREVIEW.md)（英語）を参照してください。

### インストール

Python 3.10 以上が必要です。証明を検査するには、elan で [Lean 4](https://lean-lang.org/install/) を導入してください。

```sh
git clone https://github.com/Liangebra/leanduet.git
cd leanduet
python server.py
```

[localhost:8765](http://127.0.0.1:8765) を開きます。基本機能に Node.js、データベース、AI の API キーは不要です。

既存の Lean / Mathlib プロジェクトを利用する場合は、依存関係をビルドしてから実行します。

```sh
python server.py --project /path/to/project
```

オンライン版は静的なデモです。**Open Lean project folder** は選択したプロジェクトをブラウザー内でソース索引します。アップロード、ビルド、翻訳、検証は行いません。Lean による検査や定理検索はローカルサーバーで行います。[プロジェクトリーダーの制約](docs/PROJECT_READER.md) を参照。

### ワークベンチ

- 左側で Markdown + LaTeX の数学文書を作成・開き、ソース、分割プレビュー、閲覧を切り替えられます。数式をクリックすると LaTeX ソースを編集できます。未対応の数式もソースのまま残ります。任意の自然言語の証明に対する決定的な変換は未完成です。別途、任意の AI 支援による候補生成を試験的に提供しています。
- Lean プロジェクトのフォルダーを開き、ファイル、Lake メタデータ、定理・定義一覧、プロジェクト内 import を閲覧できます。宣言を選ぶと右側にソースを読み取り専用で表示します。ローカルサーバーでは選択した定理の elaboration 済み証明項と推移的公理を取得できます。大規模証明の自然な叙述は未完成です。
- 数学的な証明と Lean ソースを並べて読む。ノートブック形式にも切り替え可能。
- elaboration 後の証明項、局所仮定とその型を調べる。
- ローカル Lean で tactic のソース範囲、前後の目標、記録された参照を必要なときに取得できます。これは elaboration の観測であり、著者の推論全体を示すものではありません。[trace schema](docs/INFOTREE_TRACE.md) を参照。
- 推論箇所を選択し、適用可能な定理を検索して検査済みの候補を確認する。
- 制御された数学的記述を組み合わせ、中間命題の型を Lean で推論する。
- 存在証明の証人と依存する証明義務をまとめて編集する。
- 通常の推論行の間に、明示された論理和の二分岐証明を複数配置できる。分岐内の仮定は局所スコープに留まり、共通の結論だけが親に戻る。
- ローカル保存、Lean ファイルと作業状態のエクスポート。英語、中国語、日本語の型に基づく説明。

- 自由な探索ノートに予想、反例、未完成の議論を記録し、必要な数式だけを形式的な検査に渡せます。

LeanDuet は共通の型付き数学表現を介して、通常の数学的証明と Lean の間を双方向に変換することを目指します。中核の変換機構は大規模言語モデルに依存せず、AI は任意の拡張機能です。現在は限られた構造のみを扱う研究用プロトタイプで、任意の教科書の証明を変換できるわけではありません。

[アーキテクチャと研究方針](docs/ARCHITECTURE.md) · [主要な研究課題](https://github.com/Liangebra/leanduet/issues/127)

### なぜ LeanDuet なのか

Lean が検査するのは証明項であり、数学的な説明文そのものではありません。LeanDuet は、その証明構造を編集可能な数学的記述として提示し、推論の選択を保持することを目指します。型推論、定理検索、構造の検査は Lean が担います。

[研究資料](docs/RESEARCH.md)、[TMN](lean/TMN.lean)、[依存文脈](lean/Dependent.lean) を参照してください。

### 開発状況

研究用の初期プロトタイプです。証明同期器は制限付きの単一定理ソースに対応し、ブラウザーのプロジェクト索引は字句的ですが、ローカルバックエンドは選択した定理の証明項を抽出できます。自由な日本語から Lean への変換、大規模 Lean 証明の自然言語叙述、完全なプロジェクト LSP などは今後の課題です。自由な自然言語、任意の帰納型に対する場合分け、完全な LSP、宇宙多相な定理の出力、元のソースを保持する編集は今後の課題です。ローカルサーバーはサンドボックスではありません。信頼できる Lean コードのみ実行してください。AI と Informath はオプションです。[設定](docs/CONFIGURATION.md) を参照してください。

### コントリビューション

証明例、数学用語、形式モデル、テスト、エディターの改善を歓迎します。

[貢献ガイド](CONTRIBUTING.md) · [初心者向け Issue](https://github.com/Liangebra/leanduet/issues?q=is%3Aissue+is%3Aopen+label%3A%22good+first+issue%22) · [ロードマップ](docs/ROADMAP.md)

MIT · Lean / Mathlib の公式プロジェクトではありません。
