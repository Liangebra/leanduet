# Distribution and research-preview release policy

LeanDuet has a static web demo and a local trusted-code service. These are
different capabilities. The first downloadable alpha is intended to be a
fixed, citable research preview, not a claim of general mathematical
translation fidelity.

## Portable archive

After publication, download the versioned ZIP from Releases, compare its
SHA-256 with the companion checksum file, and extract it. Requires Python
3.10 or newer. Install elan and the selected Lean toolchain for actual proof
checking. Start with:

- Windows: `start.bat` (or `py -3 launch.py`)
- Linux/macOS: `sh start.sh` (or `python3 launch.py`)

Visit http://127.0.0.1:8765. Pass `--project /path/to/project` to the launcher
for a trusted, already built Lean project. No AI provider is required for
the basic editor. For experimental AI features use the documented optional
provider configuration. The online demo cannot execute Lean.

## Container

The preview image bundles Python and the repository's pinned Lean version;
it does not bundle Mathlib or the Riemann hypothesis repository. Build locally:

```sh
docker build -t leanduet:local .
docker run --rm -p 127.0.0.1:8765:8765 leanduet:local
```

After an authorized release, replace the image name with
`ghcr.io/liangebra/leanduet:<released-version>` (tag without the leading v).
Use the exact tag or OCI digest for reproducible research, not a moving
latest tag. Only the container's internal interface is bound broadly; the
host port **must** be published to loopback. This is not a sandbox or a
public multi-user deployment. Run only trusted Lean code; avoid privileged
containers, mounting the Docker socket, or mounting private directories.
The image runs as an unprivileged user. Arbitrary external projects, toolchain
changes and persistent Mathlib caches require separate configuration and are
not part of the first container smoke test.

## Maintainer release procedure

1. Merge and validate the relevant features. Run real-provider translation
   trials and record their fidelity review, limitations and exact revisions.
2. Ensure the exact main commit's Tests workflow succeeded. Create the
   intended alpha tag (e.g. `v0.1.0-alpha.1`) on that tested commit.
3. Manually dispatch Distribution from main with the existing tag and
   explicit acknowledgement of the experimental acceptance gate.
4. The workflow checks the tag and the main CI run, builds the archive, runs
   archive and container smoke tests, then publishes the exact container tag
   and a GitHub pre-release with checksums. It will not publish on normal
   pull requests or ordinary pushes. Do not reuse an existing tag.
5. Verify that Releases and Packages display the assets and container digest.
   Package visibility and inherited repository permissions may need to be
   checked in GitHub settings.

No public package or release is created merely by adding this workflow.
The image is a versioned build, not a bit-for-bit reproducible build: the
base OS and elan installer may change. No API keys are included in artifacts.
See [registry packages](PACKAGES.md) for npm and PyPI builds. Desktop extensions remain experimental design work.
