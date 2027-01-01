# Lean and Markdown file workspace

Start the local server with the folder you want to edit:

```sh
python server.py --workspace /path/to/proofs
```

Open the loopback address printed by the server. Expand **Local files** in the explorer and click **Connect / refresh**. The path is on the machine running LeanDuet. In Codex Cloud it is a path on the Cloud computer. The existing browser file picker and Lean project reader remain available.

## Open, create, and save

- Filter by a relative path, select a `.lean`, `.md`, or `.markdown` file, and click **Open**. Lean opens as source. Markdown opens in the math document editor with LaTeX support.
- Enter a path such as `Notes/Example.md` or `Proofs/Example.lean` and click **Create file**. Parent directories are created when needed.
- When a sibling with the same stem exists, both files appear side by side. **Open counterpart** switches which side is editable and saved. Generated Lean can also be loaded as an independent candidate from the active Markdown file.
- Use **Save to disk** or Ctrl/Cmd+S on the active file. If the disk revision has changed, the editor preserves the draft and reports the conflict. **Reload** asks before replacing unsaved text. Drafts and candidate choices are retained while switching files in the current tab.

Lean reads and checks use the mounted directory's Lake project when it contains a Lake file. You can pass `--project /path/to/lake-project` explicitly. Plain folders use their Lean toolchain through elan. The server opens only regular Lean and Markdown files under the mounted root and skips hidden, dependency, and build directories. Lean executes trusted local code.

## Read and export

- From a saved Lean file, **Read Lean** renders a Markdown reading of the elaborated proof evidence. Each declaration includes a source link and a transitive axiom report. Code that depends on `sorryAx` is marked unfinished. The reading covers supported, discoverable public theorems and lemmas and uses bounded proof trees.
- From Markdown, use **Compile locally** and resolve any offered interpretations. The resulting Lean can be loaded, edited, and checked in the existing editor. Exports preserve the loaded Lean text, and the report identifies hand edits and the current check status. Supported documents use explicit local context, formulas, and proof citations. The compiler reports unresolved fragments outside its grammar.
- **Create counterpart** creates the sibling at its corresponding path. **Export counterpart** downloads the conversion. The create operation preserves any existing file with that name.
- Select multiple files and use **Export selected** for a ZIP. **Select filtered** adds the current search results and keeps selections made with other filters. The archive retains both directions' relative paths, changes extensions, links references between included proof readings, and includes a conversion report. Markdown candidates can use `依赖 Module.Name。` to cite another exported Lean module by its intended Lake path. Check the generated project through Lake. A batch accepts up to 256 inputs and 16 MiB of output.

For the generic browser regression, run `python tests/file_workspace_browser.py` with Lean, Node, and Playwright Chromium available. It creates its own fixture project, opens both file types through the editor, and builds two exported Lean files with a real cross-module import.

## Saved project sources

Run `leanduet open PATH` or `python cli.py open PATH`, then connect Local files. Use Index saved sources to search by kind, qualified name and module path. Select a match to see local direct imports and the remaining transitive imports. External modules are leaves. These are source-level candidates. For proof evidence use Read Lean, native checks or the imported project reader.

For a move, enter the original relative path or select one file with the path field empty. Check Operate on folder for a directory. Trash moves to a unique path under .leanduet-trash. Recover files from there manually. Only source-only folders are eligible. Rename does not rewrite imports. Avoid concurrent filesystem operations. Close other editors before restructuring the tree.

Export saved project preserves UTF-8 Lean, Markdown and TeX sources, root Lake files, hashes and candidate document links. TeX is raw source. Save all edited files first. Restore with `leanduet restore leanduet-workspace.zip --into NewProject`, inspect the sources and then open the new directory. Restore dependencies before building. The archive excludes hidden files, build products, unrelated assets, empty directories, editor history and unsaved candidates. Maximum size is 2 MiB per file and 128 MiB total. Export selected is a separate conversion report and output bundle. Keep the saved project ZIP alongside it.

Export selected includes input copies under Sources/ (prefixed with additional underscores on conflict). The report records failed conversions. Read Lean also lists constants occurring directly in the elaborated type and proof term, separately from Lean's transitive axiom report. Export text downloads the active buffer, including raw TeX.
