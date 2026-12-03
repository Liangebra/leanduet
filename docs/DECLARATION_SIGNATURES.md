# Native declaration signature inventory

This is an initial bridge toward the typed, environment-dependent rule library
(#127, #128). It consumes actual Lean declarations, not theorem names
interpreted as English phrases.

```sh
python scripts/declaration_signatures.py Eq.trans And.intro Exists.intro
python scripts/declaration_signatures.py --project /path/to/mathlib4 --import Mathlib.Topology.Compactness.Compact IsCompact.image
```

Run only in trusted local Lean/Lake environments. The API accepts up to sixteen
exact ASCII declaration names and trusted imports; it does not execute text
from a language pack. Unknown declarations are explicitly missing. No search,
LLM, proof generation or global corpus extraction occurs.

Each known declaration is represented by the existing checked kernel-judgment
codec for its constant instantiated with rigid universe parameters, plus its
ordered Pi telescope. Roles (type, object, proof, instance) are observations
from Lean; they do not assert that every proof binder is explicit, or that
every object is recoverable from a sentence. The full encoded type is
authoritative; pretty-printed role types are explanatory only. A signature
round trip does not verify a natural-language rendering or an application.
No typed grammar integration or cache across environments is claimed yet.
Use the same actual Lean environment to elaborate candidate applications.

CI exercises core Lean declarations and missing names, then independently
tests Mathlib compactness, subgroup closure and additive maps at v4.19.0.
The browser's existing kernel-IR validator checks the same representation.
