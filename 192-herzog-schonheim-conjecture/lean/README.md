# Herzog–Schönheim for five primes

Ali Uyar · [Paper and supplementary material, v2](https://doi.org/10.5281/zenodo.25139322)

[Challenge.lean](Challenge.lean) defines the statements. [Solution.lean](Solution.lean) proves both for arbitrary universes in the namespace `HerzogSchonheim.Results`.

* `theorem94` proves that any partition of a finite group into at least two left cosets repeats a subgroup index if at most five distinct primes divide the group order.
* `corollary941` applies even to infinite groups. If a finite partition into at least two left cosets has pairwise distinct subgroup indices, the quotient by the intersection of the normal cores is finite and at least six distinct primes divide its order.

## Reproduce

With Elan installed, run these commands from the directory containing this file.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env leanchecker -v Challenge HerzogSchonheim Solution Verify
```

Lean and Mathlib are pinned to 4.35.0. The archive has 469 Lean files and 40,191 lines by `wc -l` (40,193 physical lines including two unterminated final lines). There are no proof placeholders. [Verify.lean](Verify.lean) checks the signatures and audits dependencies. Both results use exactly `propext`, `Classical.choice` and `Quot.sound`. The finite checks are proved in Lean. No Python output or classification of finite simple groups is assumed.

AI coding agents operated by Ali Uyar assisted with research, formalization, testing and exposition. Independent human peer review is pending. The unrestricted conjecture remains open.
