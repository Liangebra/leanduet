# Configuration

## Local service
Python 3.10+ and optional Lean via elan. The repository pins Lean 4.19.0. Use python server.py --project /absolute/path for built Lake projects. The service binds to loopback and is not a sandbox.

## Optional AI
Set LEANDUET_AI_URL to the full OpenAI-compatible chat-completions endpoint, LEANDUET_AI_MODEL and optionally LEANDUET_AI_KEY. Existing proof and interpretation requests require consent. The imported-project Chinese reading draft sends only the selected declaration's bounded source, Lean proof-term evidence, InfoTree observations and transitive axiom list after a separate confirmation. The math-document formalization request sends the current document and source-ranged discourse graph after confirmation. It returns an unverified Lean candidate; generation does not execute it. Review and load the candidate, then separately confirm before running Lean because elaborators and tactics are not sandboxed. `#print axioms` results and `sorryAx` status are reported after that check. No provider output certifies Chinese-source fidelity.

## Informath
Install upstream independently; set LEANDUET_INFORMATH_ROOT and optionally LEANDUET_INFORMATH_BIN and LEANDUET_INFORMATH_TOOLCHAIN. Compatibility with an installed upstream runtime remains unverified.

## Development
Run node --test tests/*.test.mjs, python -m unittest discover -s tests, lean examples/Compose.lean, lean lean/TMN.lean, lean lean/Dependent.lean and the semantic integration scripts. For browser tests install playwright and Chromium. See .github/workflows/ci.yml and .github/workflows/pages.yml.

### Provider authentication boundary (planned)

A provider is optional. The local deterministic compiler and existing typed
reader do not require credentials. Current AI assistance supports a configured
OpenAI-compatible endpoint, model and optional API key. Future OAuth sign-in
must use each supported provider's documented authorization-code/PKCE or
device-flow mechanism, only when officially offered for third-party API access;
no shared browser session scraping or universal ChatGPT login assumption.
Tokens stay in the local backend or OS credential store, never in the proof
IR, browser workspace, logs or Git. Login, refresh, revocation and consent are
adapter operations. OAuth has not yet been implemented.
