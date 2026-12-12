# Seven-Colorability of $K_7$-Minor-Free Graphs

**Author** Ali Uyar (Vienna, Austria · [aliuyar.dev](https://aliuyar.dev/) · [github.com/aliuyar1234](https://github.com/aliuyar1234))  
**Domain** Graph Theory · **Date** 2026-12-12  
**Paper** [PDF](./PAPER.pdf) · [LaTeX](./PAPER.tex) · **DOI** [10.5281/zenodo.25109654](https://doi.org/10.5281/zenodo.25109654) · [Web](https://aliuyar.dev/math/hadwiger-k7-minor-free-7-colorable/)

Every finite simple graph with no $K_7$ minor admits a proper coloring with at most **seven colors**. Hadwiger’s conjecture at $t=7$ asks for six colors and remains open.

[Albar and Gonçalves](https://doi.org/10.1002/jgt.22203) proved that eight colors suffice. [Dvořák, p. 1](https://arxiv.org/pdf/2609.13818v1#page=1) recorded the seven-color question as open in September 2026. Jakobsen’s 1971 result assumed exclusion of $K_7^-$, obtained by deleting one edge from $K_7$. The recent six-color results of [Kawarabayashi–Simon](https://arxiv.org/abs/2612.03262) and [Erginsoy](https://arxiv.org/abs/2612.04223) concern that smaller class. [Erginsoy’s two-apex theorem](https://arxiv.org/abs/2612.07532) concerns sufficiently large seven-connected graphs. The proof here uses none of those three December preprints.

## Proof

The [paper](./PAPER.pdf) and [source report](./R2_REPORT.md) use the external results in §1 from [Rolek–Song–Thomas](https://arxiv.org/abs/2208.07335v2), [Lafferty–Liu–Rolek–Yu](https://arxiv.org/abs/2509.07144v1), [Kriesell–Mohr](https://arxiv.org/abs/1911.09998v2) and [Dvořák](https://arxiv.org/abs/2609.13818v1). The proof is conditional on those inputs, particularly Theorems 2–4 and the target table in §2 of Dvořák’s preprint.

- Sections 2–5 prove property $(*)$ for $K_{2,r}$ by packing two spanning forests, exclude four-cycles in seven-cuts and reduce the relevant neighborhoods to nine types.
- Sections 6–9 bound the gain in $e-5n$ on a robust region. Contracting two stars forces adjacent centers to have exactly two common neighbors. A random choice of blocks gives disjoint groups. Induced four-cycles bound extra edge losses across groups.
- Section 10 gives seven rational prices. The resulting expected gain exceeds the upper bound. The local estimate has a 16-case hand calculation and two exhaustive checks.
- Appendix A considers a hypothetical minor-minimal counterexample to six-colorability. A degree-seven vertex in no five-clique has no degree-seven neighbor and at most three degree-eight neighbors in no five-clique.

## Reproduce

From the extracted directory, run Python 3.10 or later with assertions enabled. The [verifier](./verify_r2.py) uses the standard library, takes no inputs and needs no network access. The following commands compare the entire output to the [archived log](./R2_VERIFICATION.txt).

```sh
python3 -B verify_r2.py > replay.txt && cmp replay.txt R2_VERIFICATION.txt
/opt/homebrew/bin/tectonic PAPER.tex
```

The staged run exited 0 and matched the log byte for byte. Of 1,240 nine-vertex graphs, 929 had no four-clique. The two demand tests left 25 and then 16. The neighborhood union bound left nine. Both exact evaluations of all 471 block inequalities gave minimum slack $77/432000$. The last line is `PASS. All finite claims checked with exact arithmetic.` The PDF hash below identifies the archived build. A fresh build can have a different timestamp.

## Scope and provenance

The [independent adversarial AI referee audit](./R2_REFEREE_AUDIT.md) of the report and verifier returned `SOUND (NO ERRORS FOUND)`. The finite checks cover the enumerations and exact arithmetic. The reduction, gluing, contraction bounds and probability argument require mathematical review. There is no Lean 4 formalization. Independent human peer review is pending.

The research, proof, software, manuscript and separate audit were prepared with AI coding agents operated by Ali Uyar (December 2026). The archive is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The report and audit use relative paths for portability. The audit records the original input hashes and identifies the distributed report in an editorial note. The verifier and its log are unchanged.

## SHA-256

| File | SHA-256 |
| --- | --- |
| `PAPER.pdf` | `0a241445e8b7d3d9cae7406f1feb89a23668bcc60fd48e00f173e6285fdf89eb` |
| `PAPER.tex` | `19bab0ae6b79fc89d6e37a146e8a4b75774eafb64bac829db3f50ff3d23ec2d8` |
| `R2_REPORT.md` | `a9f50389f68c25614fcef5f0e3f1bc6b1b7e108a561492f09100142f06a28fda` |
| `R2_REFEREE_AUDIT.md` | `189a975fd37e4e6620f397db7f38477bab102ace9a9f0eb01dcf1fbbeb9b49ce` |
| `R2_VERIFICATION.txt` | `aadba6795422618b13478fc70e5ddded485d3233f9f95e66b910862ade5983e6` |
| `verify_r2.py` | `37dd9b3514ae79b170db423d1afe04472bd382ce0983796d6689cbfa7f38103a` |
| `metadata.json` | `139557037dab1d073d9948366df848797c39f95d410be91f8d2b97287c580460` |
