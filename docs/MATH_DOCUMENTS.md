# Markdown + LaTeX mathematics documents

Updated 2026-11-29. The mathematics document is an authoring and reading
surface that shares one source string between the left editor, live preview,
formula-source control, local workspace, and `.md` export. It is independent
from the existing controlled proof draft and Lean source.

## How to edit

1. Choose **New math document** for a blank document, or **Open document** in
   the Explorer rail. Open a `.md` or `.markdown` file to preserve its ordinary
   prose and LaTeX.
2. Choose **数学文档 Math document** in the mathematics tabs.
3. Use **源码 Source** to edit Markdown directly, or **源码 + 预览 Source +
   preview** to see the rendered document while editing. **预览 Preview** is
   the reading surface.
4. Click a rendered formula. Its LaTeX source appears below the editor; edits
   update the same Markdown source and preview. Text, symbols, and unsupported
   formula source remain in the textarea.
5. `Ctrl+Shift+M` inserts a display-math block. `Tab` inserts two spaces and
   `Enter` retains existing indentation. The Markdown document is saved in the
   local workspace and can be exported as `.md`.

Example input:

```markdown
## Tychonoff 乘积定理

**定理** 一族紧空间的乘积空间仍然是紧空间。

**证明** 设 $\{X_i\}_{i\in I}$ 为一族紧空间。令
$$
X=\prod_{i\in I}X_i.
$$
```

## Rendering and synchronization limits

The preview uses a small presentation parser and constructs MathML nodes with
`textContent`; it does not interpret document HTML or execute TeX. Current
support includes common Greek letters, relations, set operators, arrows,
products and sums, subscripts and superscripts, fractions, roots, and selected
font commands (`\mathcal`, `\mathbb`, `\mathrm`, `\mathbf`, `\text`). An
unsupported macro remains visible as its original formula source. This is not
a complete LaTeX renderer; the document records source offsets for formulas,
not a full Markdown or TeX syntax tree.

Editing the left document always updates its source and preview. With a local
AI provider configured, **生成 Lean 候选 / Formalize prose** sends the current
document and its source-ranged discourse graph after confirmation. The model
may return a Lean candidate plus semantic steps that cite exact document
spans; unsupported or ambiguous spans must be listed as unresolved. If no
sentence can be justified as Lean code, it may return no candidate and mark
every mathematical span unresolved instead of fabricating a placeholder.
LeanDuet validates source IDs and resolves exact quoted Lean excerpts to UTF-8 byte ranges locally. Repeated or missing excerpts are rejected unless an exact matching range disambiguates them. It retains the original text,
and keeps the right editor unchanged until a candidate is explicitly loaded.
A single request currently supports documents up to 32 KiB and 128 discourse
spans.

Generation does not execute Lean code. Review the candidate, load it into the
right editor, then use **Check in Lean**. For a generated candidate, this is a
separate confirmation because Lean elaborators and tactics are not sandboxed.
The explicit check compiles the current code and runs `#print axioms` for the
listed declarations. `sorryAx` is reported as unfinished; other transitive
axioms are shown. A successful Lean check validates the code term, not whether
the AI interpretation faithfully formalizes every sentence. On provider or
range-validation failure, both editors remain intact; compile errors leave the
candidate and diagnostics in the review panel rather than replacing the right
editor.

After loading a candidate, the right Lean source is independently editable.
The restricted controlled-language synchronizer does not rewrite it. Editing
invalidates the old candidate's code-position links and verification; **Check in
Lean** checks the current revision and re-discovers supported named public
theorem/lemma declarations for axiom audit. The audit discovery is lexical, not
a complete inventory of arbitrary Lean metaprogramming or private declarations.
Local save and workspace export preserve the independent editing mode, but
do not restore stale evidence links or prior verification after reopening.

The AI-assisted route is an opt-in prototype, not unrestricted natural-language automation.
Only that optional route requires `LEANDUET_AI_URL` and `LEANDUET_AI_MODEL`; Tychonoff and other
Mathlib results also require starting the server in a Mathlib-enabled Lake
project. The independent Alexander-route Tychonoff document remains a
reference case, not a model-generated translation. It is independently
written and is not a quotation from Zhang Dexue. Free-Chinese translation
quality and fidelity have not yet passed that end-to-end acceptance test.

## Model-independent document compiler (initial fragment)

The primary Compile locally action works even in the browser-only demo. It
recognizes a deliberately bounded concrete grammar for explicit propositional
statements and a direct two-premise inference or two-arm disjunction argument.
It invokes the existing formula parser and scoped proof-graph compiler, rather
than searching for proofs or requesting an AI completion. Ambiguous duplicate
hypotheses, inconsistent goals, unsupported prose and open obligations block
export without changing either editor. The current source alignment is at
statement/proof-block granularity only. Lean checking is separate. The AI
assistance action remains explicitly optional; it is not used as a silent
fallback. General mathematical prose, dependent binders, Mathlib statement
elaboration and proof-route translation remain research tasks.

### Explicit dependent context

The document compiler also accepts one declaration per line under a standalone
`**定理**` heading. Use `给定 name：\(type\)。` for typed objects and
`假设 name：\(type\)。` for named premises. Earlier names are in scope in
later types. The formula grammar accepts Lean-style function application and
LaTeX logical operators in these declarations. Follow them with
`证明目标：\(goal\)。` and a standalone `**证明**` heading. The proof
body uses the existing scoped proof-draft syntax. An optional `依赖 Module.Name。`
line names the Lean module to import. Run the editor against the corresponding
Lake project to check the generated code.

[The Alexander-route cover contradiction](../research/tychonoff/CoverContradiction.md)
is independently written Chinese with explicit witnesses and proof citations.
Its second existential witness is a set whose type depends on the first
witness, a coordinate index. The document editor retains distinct scoped
proof candidates for supported ambiguous citations. Select one, load the
generated source, and run **Check in Lean** to verify that candidate in the
original telescope.

A scoped theorem heading may supply a declaration name, for example
`**定理** alexander_finite_intersection`. This name is used in the Lean
candidate and its axiom audit. The
[finite-intersection document](../research/tychonoff/FiniteIntersection.md)
and the cover contradiction use distinct names so the Mathlib integration
test can compose their generated proofs.

A scoped document may list multiple `依赖 Module.Name。` lines. A
`宇宙 u v。` line declares universe levels and a header such as
`**定理** Notebook.result` supplies a qualified theorem name. A binder
introduced by `实例 inst：\(type\)。` becomes a Lean instance parameter.
Exact declaration citations with ordered local arguments, such as
`CompactSpace.nonempty_sInter using closedHere, finiteHere`, use the same
scoped proof graph. Lean resolves the declaration, its implicit arguments,
and its typeclass instances when the candidate is checked.

See [the local file workspace](FILE_WORKSPACE.md) for mounted documents,
side-by-side counterparts, and directory-preserving export.

One Markdown file may contain several named scoped theorem sections. Put
shared dependency and universe declarations above the first heading. Start
each section with its own named theorem heading and telescope. The generated
Lean declarations appear in document order, so a later proof can cite an
earlier theorem by its exact name. The combined candidate is available when
every section is complete and theorem names are distinct. Candidate choices
point to document line numbers, and the Lean check audits every theorem.
