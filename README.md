<p align="center"><img src="web/logo.svg" width="64" alt="LeanDuet"></p>
<h1 align="center">LeanDuet</h1>
<p align="center"><a href="https://github.com/Liangebra/leanduet/actions/workflows/ci.yml"><img alt="Tests" src="https://img.shields.io/github/actions/workflow/status/Liangebra/leanduet/ci.yml?branch=main&style=flat-square"></a> <a href="LICENSE"><img alt="MIT" src="https://img.shields.io/badge/license-MIT-blue?style=flat-square"></a></p>
<p align="center"><a href="README.md">English</a> · <a href="README.zh-CN.md">简体中文</a> · <a href="README.ja.md">日本語</a></p>

<p align="center">A bidirectional mathematical language compiler and proof editor for Lean.</p>
<p align="center"><a href="https://liangebra.github.io/leanduet/">Try the editor</a> · <a href="https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1">Download</a> · <a href="docs/RESEARCH.md">Research</a> · <a href="https://liangebra.github.io/leanduet/community.html#en">Community</a> · <a href="https://github.com/Liangebra/leanduet/discussions">Discussions</a></p>

Open a trusted project from source · `python cli.py open PATH` · [CLI / npm / PyPI](https://github.com/Liangebra/leanduet/blob/main/docs/PACKAGES.md) · [Workspace](https://github.com/Liangebra/leanduet/blob/main/docs/FILE_WORKSPACE.md)

---

[Research Preview v0.1.0-alpha.1](https://github.com/Liangebra/leanduet/releases/tag/v0.1.0-alpha.1) · [Portable ZIP](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.zip) · [SHA-256](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/leanduet-v0.1.0-alpha.1.sha256) · [Setup and Docker](docs/DISTRIBUTION.md)

Verify the checksum and extract the ZIP. Run `start.bat` on Windows or `sh start.sh` on macOS/Linux, then open http://127.0.0.1:8765. Checking proofs requires Lean. Review all generated translations before use.

[Orbit 129 experiment bundle](https://github.com/Liangebra/leanduet/releases/download/v0.1.0-alpha.1/LeanDuet_Orbit129_main_66ce066.zip) · Four proofs, native evidence, dependency records and reproduction scripts. The bundle is a separate download.

### Try a proof in two minutes

Open the [online editor](https://liangebra.github.io/leanduet/) and open the Explorer and select **Try guided proof**. Edit a small Chinese proof by cases, compile it without AI, and inspect the generated Lean candidate. To verify it, run the local editor. For the real Mathlib topology and RH reading scenarios, see the [research preview guide](docs/RESEARCH_PREVIEW.md).

### Install

Requires Python 3.10+. For proof checking, install [Lean 4](https://lean-lang.org/install/) with elan.

```sh
git clone https://github.com/Liangebra/leanduet.git
cd leanduet
python server.py
```

Open [localhost:8765](http://127.0.0.1:8765). No Node.js, database or AI key is needed to run the editor.

To use an existing Lean or Mathlib project, build its dependencies first, then run:

```sh
python server.py --project /path/to/project
```

The [online editor](https://liangebra.github.io/leanduet/) is a static demo. **Open Lean project folder** indexes a selected directory locally for source browsing; it does not upload, build, translate or verify that project. For local imported-declaration extraction, start `python server.py --project /path/to/project` and open the same folder in the browser. See [project reader limits](docs/PROJECT_READER.md).

### Workbench

- Create or open a Markdown + LaTeX mathematical document in the left pane. Switch among source, split preview and reading views; click a rendered formula to edit its LaTeX source. The optional proof-structure panel marks source-ranged discourse and formula candidates without claiming they are formalized. Unsupported formulas remain visible as source. The deterministic controlled-language route is limited; a separate opt-in AI prototype can propose Lean candidates with source links, not verified translations.
- Open an existing Lean project folder for searchable files, Lake metadata, declaration lists and import navigation. With the local project backend, a selected theorem can build its module dependency closure and expose a depth-bounded reading of the actual elaborated term, with transitive axioms listed. This is not yet a polished traditional proof or tactic-to-paragraph source alignment.
- Read a mathematical proof next to its Lean source, with native Lean completion (Ctrl+Space), or switch to a notebook layout.
- Inspect elaborated proof terms, local hypotheses and their types.
- Capture actual tactic ranges, goal states and local references on demand with the local Lean backend; see [the trace schema](docs/INFOTREE_TRACE.md).
- Select a proof occurrence, search applicable rules, and review a checked replacement.
- Enter a supported LaTeX formula for typed proof completion, or compose controlled mathematical sentences with intermediate propositions inferred by Lean.
- Edit existential witnesses together with their dependent evidence.
- Interleave ordinary proof lines with multiple nested two-branch proofs for explicit disjunctions; branch-local assumptions stay scoped, and only shared results return to the parent.
- For conjunction and equivalence goals, bounded child-goal blocks prove each component or direction in an isolated scope. Existential goals accept an explicit, typed local witness and keep its property as a child obligation; open proof holes remain marked as obligations.
- State a named local claim with `local lemma h : $P$`, then indent a `proof` block. Its child declarations expire at closure; only a proof candidate for `$P$` returns to the parent, and incomplete claims keep later context provisional.
- A bounded “take an element satisfying …” request can retain both universal introduction and existential witness extraction when the goal and typed context support both. Set-restricted requests keep membership as a premise or witness fact and require an explicit element type; a known carrier can rule out a mismatched annotation. Choose a reading explicitly when the remaining draft cannot distinguish them; definitions and subtype coercions are not guessed.
- Preview a dependency-closed lemma and a checked refactoring that replaces the selected proof with its application. Multi-theorem editing remains experimental.
- Save locally, export Lean or a portable workspace, and read typed narratives in English, Chinese or Japanese, or import [community language packs](docs/LANGUAGE_PACKS.md).

- Explore freely in a locally saved, exportable mathematical notebook. Stage a selected formula only when you choose to formalize it. See [exploration design](docs/EXPLORATION.md).

LeanDuet aims to translate traditional mathematical proofs and Lean through a shared, typed representation. The compiler is intended to work without an LLM; AI assistance is an optional extension, not a required translation stage. The current implementation supports bounded structural fragments, not arbitrary textbook proofs.

[Architecture and research direction](docs/ARCHITECTURE.md) · [Core research tasks](https://github.com/Liangebra/leanduet/issues/127)

### Why LeanDuet?

Lean verifies a proof term rather than its exposition. LeanDuet explores how mathematical exposition can be treated as an editable view of that structure, without discarding the author's choice of inference. Its core uses Lean's elaborator, type-directed library search and explicit structural checks, not an LLM as a verifier or required compiler. See the [shared grammar task](https://github.com/Liangebra/leanduet/issues/128) and [proof abstraction task](https://github.com/Liangebra/leanduet/issues/129).

For the formal models and current experiments, see [research notes](docs/RESEARCH.md), [TMN](lean/TMN.lean) and [dependent contexts](lean/Dependent.lean).

### Status

LeanDuet is an early research prototype. Its proof synchronizer handles a restricted single-theorem source format; project browsing is a read-only lexical index, with an experimental local route for extracting selected imported theorem terms and auditing axioms. Natural-language editing into Lean still uses a controlled grammar; unrestricted prose conversion, polished Chinese narration and source alignment for large Lean proofs, arbitrary inductive case analysis, project-aware LSP, universe-polymorphic export and source-preserving semantic edits remain open. The local service is not a sandbox: run trusted Lean code only. AI and Informath are optional; see [configuration](docs/CONFIGURATION.md).

### Contributing

Proof examples, mathematical vocabulary, type-theoretic models, tests and editor improvements are welcome.

[Contribution guide](CONTRIBUTING.md) · [Good first issues](https://github.com/Liangebra/leanduet/issues?q=is%3Aissue+is%3Aopen+label%3A%22good+first+issue%22) · [Roadmap](docs/ROADMAP.md)

MIT · Independent project, not affiliated with Lean or Mathlib.
