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
products, sums, unions, intersections (including \bigcup and \bigcap), set
difference (\setminus), subscripts and superscripts, fractions, roots, and selected
font commands (`\mathcal`, `\mathbb`, `\mathrm`, `\mathbf`, `\text`). An
unsupported macro remains visible as its original formula source. This is not
a complete LaTeX renderer; the document records source offsets for formulas,
not a full Markdown or TeX syntax tree.

Editing the left document currently updates only its source and preview. It
does **not** generate Lean code or change the proof editor. The right-hand Lean
pane continues to show the current proof draft, so the interface explicitly
states that the document has not been translated or checked. The reverse
Lean-to-document route also does not overwrite author prose. A future semantic
document model must add candidate interpretations, local source-to-proof
contracts, unresolved obligations, and conflict-preserving updates before
claiming bidirectional synchronization.
