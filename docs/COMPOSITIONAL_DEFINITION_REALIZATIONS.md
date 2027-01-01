# Compositional native definition realizations

Stacked on #170. The existing checked proof-goal expression realization
module now has a general entry point for an actual field of a validated
native judgment: term, type, or a context entry's type. It does not accept
an arbitrary free expression as a checked judgment. The old proof-goal
API retains its existing behavior.

The structural realization traverses the native expression constructors:
local slots, bound indices, applications, explicit dependent products,
known sorts and literals. For a named application, the original native
declaration signature determines the explicit operand positions; hidden
arguments remain in the original structure. Known mathematical notation
uses the existing reviewed realization relation. An unregistered
declaration is represented by its name and visible operands, not a new
per-declaration translation rule. Unsupported constructors or scopes are
rejected. Anonymous nondependent products can be rendered as arrows in
the new typed projection; Prop and Type are admitted only by the typed
presentation option or the existing Lean syntax option.

The actual definition reader uses the same module for every parameter
type, result type and definition value. Signature requests are bounded
to 16 distinct declarations across the entire reading and are obtained
from the explicitly trusted source being read, with cached exact
signature records. The existing proof-specific endpoint keeps its
previous restrictions. Source revision changes cancel the publication
of the reading. The old display-based helper remains for the independent
legacy regression, not as a silent fallback in the editor.

The resulting Markdown is reparsed by the existing document compiler and
reconstructed in a fresh native environment. The #170 exact closed
type/value comparison remains mandatory: omitted implicit evidence,
changed binder identity, incorrect notation, or absent source-local
dependencies cannot be accepted merely because the prose looks plausible.

Acceptance: a parameterized predicate, a quantifier referring to a local
predicate and a previously unknown source-local definition, and a
dependent identity definition. The test deliberately corrupts native
pretty text for all fields, checks that every requested signature is
queried at most once, and independently checks the resulting native
closed structure and exported Lean. No AI provider is required.

Limits: this is still a controlled realization fragment. There is no
new natural-language inference or arbitrary definition grammar. Implicit
and unsupported binders, partially applied constants, nonrepresentable
notation, and universe-polymorphic definitions can still be rejected.
Repeated signature requests elaborate the same trusted source; a
persistent reading snapshot and cross-request external environment
fingerprint are future hardening. Source comments, declaration modifiers,
and arbitrary expression-level editing are not yet preserved. The
next step is to attach stable occurrence/source anchors to these
realizations and use checked local edit transactions. CI acceptance is
required; no claim of full definition coverage or performance improvement.
