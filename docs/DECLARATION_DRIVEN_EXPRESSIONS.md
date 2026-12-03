# Declaration-driven expression realization

The reviewed notation table is a presentation preference, not the domain of
the compiler. A native constant application that lacks a preferred notation
can use a generic name-and-argument form. Exact declaration identity and
ordered explicit positions are read from its native signature. All hidden
arguments, instances and levels remain in the projection. No automatically
invented natural-language label is treated as mathematical meaning.

The editor lazily requests only signatures encountered along visible operands,
with a budget of sixteen distinct declarations. A missing/unsupported
signature or ambiguous printed name stops recovery; no silent approximation.
The returned formula is elaborated by Lean in the original scope and compared
with the original native expression. The qualified-name presentation mode
is opt-in at the parser boundary; ordinary presentation parsing is unchanged.

Limits: fully saturated constant applications, explicit visible arguments,
printable ASCII declaration names; native binders and local applications
remain subject to their existing restrictions. Hidden argument reconstruction
can be ambiguous: exact/alpha/definitional status must be reported. This
is not yet an unrestricted Chinese lexicon or an automatic semantic synonym
generator. Performance is bounded but each missing signature currently costs
a native request; later work should batch and cache by environment revision.
