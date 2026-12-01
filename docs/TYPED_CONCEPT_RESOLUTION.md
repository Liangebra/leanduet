# Typed concept resolution

A controlled citation has a phrase and ordered local proof names. The existing
language packs provide a relation from that phrase to exact Lean declarations,
not a globally unique inverse. The new editor action retains all lexical
matches, reads signatures from the same source revision (including local
declarations), assigns ordered proof arguments, and sends at most eight plans
to the native adapter in one local context. Each attempt restores its
metavariable context. Unchecked alternatives remain visible; two checked
routes are never collapsed just because their conclusions are equal.

No general proof search runs in this action. It does not cover arbitrary
prose, explicit object/witness arguments in citations, theorem directions
encoded by Iff projections, or automatic inference of missing proof arguments.
The lower-level application plan can bind objects explicitly. The UI does
not apply replacements automatically; the pretty-printed candidate must
still pass the existing replacement check. Native route fidelity of a
re-elaborated pretty-printed candidate is not yet certified.
