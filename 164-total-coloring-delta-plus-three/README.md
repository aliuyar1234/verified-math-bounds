# Total Coloring with Δ + 3 Colors for Large Maximum Degree

Ali Uyar · [ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · Graph Theory · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [10.5281/zenodo.25121977 (v2)](https://doi.org/10.5281/zenodo.25121977) · [Concept DOI 10.5281/zenodo.25112475](https://doi.org/10.5281/zenodo.25112475) · [Web](https://aliuyar.dev/math/total-coloring-delta-plus-three-large-degree/)

**Theorem II.** Every finite simple graph of maximum degree $\Delta\ge 2^{10^{12}}$ satisfies $\chi''(G)\le\Delta+3$. After regularization, we choose a proper edge coloring and a proper vertex coloring from the same $\Delta+1$ colors. The edges whose color matches an endpoint form disjoint paths. Alternating two fresh colors along each path repairs every conflict.

**Theorem I.** For $\Delta\ge 10^{120000}$, fix any proper $(\Delta+1)$-edge coloring of a finite simple $\Delta$-regular graph. Count the missing color at each vertex as a formal loop. There is a proper vertex coloring from this palette for which sending each vertex along its chosen color gives two injections on a partition of the vertices. This weaker structure can require three repair colors.

[Paper 1](https://aliuyar.dev/math/total-coloring-delta-plus-four-lean4/) ([10.5281/zenodo.25112355](https://doi.org/10.5281/zenodo.25112355)) proves $\chi''(G)\le\chi'(G)+3\le\Delta+4$ for all degrees in Lean 4.35.0. Peng and Wu obtained the same $\Delta+3$ bound for sufficiently large maximum degree in an earlier preprint ([10.5281/zenodo.25076821](https://doi.org/10.5281/zenodo.25076821), 11 December 2026). The present proof gives an explicit degree threshold, disjoint conflict paths, and a separate two-injection theorem for arbitrary fixed edge colorings of regular graphs. The full Behzad–Vizing conjecture of $\Delta+2$ remains open.

## Reproduce

From this directory with Python 3 and assertions enabled, run

```sh
python3 -B verify_r2.py
```

[Recorded output](VERIFICATION.txt) from Python 3.14.9 shows all groups 01–22 and U1–U6 passing with exit code 0. The script uses the standard library. The U groups cover the companion argument. The checks use exact arithmetic for selected rational and Laurent polynomial inequalities and test finite combinatorial examples. They do not verify the general probabilistic proof. To rebuild the PDF, run `/opt/homebrew/bin/tectonic PAPER.tex` or `tectonic PAPER.tex` with Tectonic on the path.

## Scope and provenance

Neither theorem here has a Lean formalization. AI coding agents operated by Ali Uyar assisted with the arguments, verifier and manuscript. The [independent adversarial AI audit](R2_THEOREM_II_AUDIT.md) returned **SOUND (NO ERRORS FOUND)** for Theorem II. It examined both inductions in Section 19 and reports a separate enumeration of 104,925 configurations. That enumeration is outside the Python suite. Independent human peer review is pending.

The [source report](R2_REPORT.md) preserves the pre-audit text, including Part U for context. The audit fingerprints refer to the original files. Only local links were normalized in the report and audit, preserving line numbers. The verifier is unchanged. The paper distinguishes the product parameter $\vartheta=h/(100F)$ from the sparse slowdown $\theta=T^{-65}$ and spells out the two concentration estimates behind (27).

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier follows the repository’s [MIT license](https://github.com/aliuyar1234/verified-math-bounds/blob/main/LICENSE).

## SHA-256

| File | SHA-256 |
| --- | --- |
| [PAPER.pdf](PAPER.pdf) | `70e950f24e1b093741373f157476ed7e7d53ed00ee91ba6422a9707b5e276f82` |
| [PAPER.tex](PAPER.tex) | `b1a9c64b1666acb5ccc83702823c0cf02b16924089fb8d9270f974b87327832b` |
| [metadata.json](metadata.json) | `86090e7a38f9c83e61cadc372c7cff170d8a193aef3f070c2c6c979f4d4a4b40` |
| [R2_REPORT.md](R2_REPORT.md) | `33a8557a2e7c235e36fa152b6f0f46acc7d215f5f235ddf956b24eba2eb199c0` |
| [R2_THEOREM_II_AUDIT.md](R2_THEOREM_II_AUDIT.md) | `1ca3978f57309bda26a517470a9deb4d3e2ae08f1acae4ee648f646e53d0213f` |
| [verify_r2.py](verify_r2.py) | `640d982b309d5fdec6c04edbfe242112ef68db1c9bffb1b68cb19794a96e28cf` |
| [VERIFICATION.txt](VERIFICATION.txt) | `3b1e4d8791c5dd9dd4b28aa263d1a01fd4e02f5be65ed1979a16f4d1cb02e15d` |
