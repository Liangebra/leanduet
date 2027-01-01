# LeanDuet local packages · 0.1.0-alpha.2

Check the release and registry version before installing. The commands below describe the target versions. From a source checkout use `python cli.py` in place of `leanduet`, or install with `python -m pip install .`. Python 3.10+ is required. The npm launcher uses Node 18+ and the same Python service. Choose one installation per PATH.

```sh
npm install -g leanduet@0.1.0-alpha.2
npx leanduet@0.1.0-alpha.2 --help
# Alternative Python installation
python -m pip install leanduet==0.1.0a2
python -m leanduet --version
```

```sh
leanduet doctor
leanduet start --port 0
leanduet open "/path/to/trusted project"
leanduet restore leanduet-workspace.zip --into NewProject
```

Visit the printed loopback URL. Ctrl+C stops the service. No arguments starts it on port 8765. Set LEANDUET_PYTHON to a Python executable if detection fails. Doctor probes the packaged toolchain. A project's own toolchain and Lake dependencies must also be installed. Only run trusted sources and Lake configurations. No API key is needed. Remove with `npm uninstall -g leanduet` or `python -m pip uninstall leanduet`. For upgrades install the newer exact version.

## Reproduce

Run `python tests/file_workspace_browser.py` for paired editing, conflicts, cross-module export and Lake build. For Chromium navigation run `python tests/riemann_project_browser.py PATH` with leanprover-community/riemann-hypothesis at 3c4390f22a75b8bb51188586c5d7b42efd908d73. Follow the dependency setup in the Riemann workflow before running `tests/scenario_browser.py PATH`, `tests/riemann_project_extract.py PATH` and `tests/alexander_composition_integration.py PATH`. The first takes the edited topology documents through Lean and inspects a selected RH proof. Browser indexing alone does not verify mathematics.

## Release

Build in a clean checkout with Python 3.12, build, Node 24 and npm. Run `python scripts/package_smoke.py`. Use the same reviewed GitHub prerelease tag and GHCR suffix. Registry publication requires a successful main test run and the matching prerelease. Use PyPI pending publisher or npm trusted publisher for Liangebra/leanduet, packages.yml and environment pypi or npm respectively. If npm requires initial account publication, verify the release artifact digest and publish that tested tarball with `npm publish FILE.tgz --tag alpha --access public` under 2FA. Never overwrite a published version. Registry commands are conditional on publication.

The CLI is the integration point for an editor command opening a trusted workspace. Next extension tasks include workspace trust, service lifecycle, and mapping source positions to Lean editor selections. Typed Core, Proof IR and native adapters remain experimental. No standalone SDK, scoped packages or VS Code extension is distributed here.
