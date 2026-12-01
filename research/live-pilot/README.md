# Real local model pilot (2026-12-01)

This is a deliberately small, public-input experiment, not a benchmark and not
a substitute for the requested textbook/RH acceptance cases. It uses Ollama's
Qwen2.5-Coder 3B instruct model on a standard CPU runner without a paid API
or repository secrets. The exact model digest and Docker image identity are
recorded. A failure to load the model or return the required schema is a
real negative outcome, not replaced with a fixture.

The two independent inputs are a Chinese disjunction proof and a Lean
conjunction proof. Generation uses the existing translation trial CLI and
actual selected-source/InfoTree evidence for the reading direction.
The model receives no reference Lean solution to the Chinese problem.
Generated Lean is NEVER executed by this workflow. Review the original raw
candidate before explicitly verifying it in a separate trusted environment.

A short first trial is preferable to spending a long CPU run on the Tychonoff
proof before confirming the transport, model context, and response schema.
The model is a small baseline rather than a representative frontier model.
The workflow is limited to this research branch, does not publish a release,
and stores only public/synthetic input and model responses as short-lived
artifacts. LEANDUET_AI_TIMEOUT_SECONDS is an optional bounded override;
the usual 90-second timeout remains unchanged.
