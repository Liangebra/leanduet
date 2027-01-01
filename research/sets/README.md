# Set image monotonicity: full proof experiment

Let f : A → B and S ⊆ T. Then f(S) ⊆ f(T).

The [editable Chinese source](ImageMonotonicity.md) proves the pointwise membership form of this theorem. It deliberately does not cite Mathlib's image monotonicity theorem: take an arbitrary point of the source image, obtain its preimage witness, transport membership through the supplied inclusion, and reconstruct a witness for the target image.

The only library-level bridge used is the general membership characterization `Set.mem_image f S y`, with its explicit argument order confirmed at the pinned Mathlib revision. The example is controlled Chinese with explicit mathematical citations, not unrestricted textbook prose.

## Reproduce

Use the pinned project and installation steps in [development checkpoint](../../docs/DEVELOPMENT_CHECKPOINT.md), with `Mathlib.Data.Set.Image` added to the Mathlib cache targets.

```sh
node --test tests/document-compiler.test.mjs
python tests/scenario_browser.py ../riemann-hypothesis --scenario image-monotonicity
```

The test requires a modified source to compile, then checks the generated proof in Lean and queries its actual elaborated term. The Chinese structured reading is derived from that term, rather than copied from the input. A negative case with missing evidence must not yield an exportable proof. These are acceptance tests, not evidence of passing until the corresponding CI run succeeds.

The reverse reading is depth-bounded and not a guarantee of original prose recovery or complete proof-route equivalence.
