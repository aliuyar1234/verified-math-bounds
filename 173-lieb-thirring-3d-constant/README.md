# An Upper Bound Below 1.13 for the Three-Dimensional Lieb–Thirring Ratio

Ali Uyar · Independent Researcher, Austria · [ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Zenodo DOI 10.5281/zenodo.25121253](https://doi.org/10.5281/zenodo.25121253) · [Project page](https://aliuyar.dev/math/lieb-thirring-3d-constant-113/)

For the spinless Schrödinger operator $-\Delta-V$ with $0\le V\in L^{5/2}(\mathbb R^3)$, the sum of the absolute values of all negative eigenvalues, counted with multiplicity, satisfies

$$
\operatorname{Tr}(-\Delta-V)_- \le \frac{R_{\rm cert}}{15\pi^2}\int_{\mathbb R^3} V^{5/2}, \qquad 1\le R_{1,3}\le R_{\rm cert}<1.129971171275825<1.13.
$$

This upper factor is about **2.142% below** the dimension-lifting bound $2/\sqrt{3}\approx1.15470054$ of [Read and Schulz (2026), Theorem 2](https://arxiv.org/abs/2609.10478v2). [Corso and Ried (2025), Corollary 1.7 and the following discussion](https://doi.org/10.1007/s00220-024-05216-y) give the earlier factor 1.44655. The new estimate applies to arbitrary well shapes and any number of bound states. The conjectured value $R_{1,3}=1$ remains open.

| Argument | Strict upper bound |
| --- | ---: |
| Short proof, Section 4.5 | 1.141811640259994 |
| Directional Fourier comparison, (16h) | 1.131839427930978 |
| Modified weights and dilations, (E10) | 1.131230807106689 |
| Additional low momentum states, (J7) | 1.129971171275825 |

## Reproduce

From this directory, with Python 3 and assertions enabled, run

```sh
python3 -I -B verify_r3.py --short
python3 -I -B verify_r3.py > replay.txt
diff -u VERIFICATION.txt replay.txt
tectonic PAPER.tex
```

Both verifier modes exited 0 with Python 3.14.9 and the standard library. The [full transcript](VERIFICATION.txt) records outward enclosures. The [verifier](verify_r3.py) uses integers and exact fractions for the finite estimates. It checks the matrix data, disk integrals, 1,473 Bernstein coefficients, the Fourier multiplier on 533 final subintervals and the final combination. The interval from 1.129971171275824 to 1.129971171275825 encloses the calculated upper factor. The optimum could be smaller.

## Scope and review

The paper contains the analytical proof and all witness tables for both routes. It keeps the numbering of Sections 1–5 and Appendices A–E and J of the [source report](R3_REPORT.md). The report and verifier also cover additional questions outside the paper.

AI coding agents operated by Ali Uyar assisted with the proof, implementation and exposition. An [independent adversarial AI audit](R3_REFEREE_AUDIT.md) of the report and verifier returned **SOUND (NO ERRORS FOUND)**. Local paths in the audit were made relative for portability. The exact checks cover finite calculations. The analytical arguments require separate mathematical review. There is no Lean formalization. Independent human peer review is pending.

The preprint is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier is available under the repository’s MIT license.

## SHA-256

| File | SHA-256 |
| --- | --- |
| [PAPER.pdf](PAPER.pdf) | `7a26295f68d1c72918d79d689ea514f65a059d329f6cd54b5ab369088c08c7aa` |
| [PAPER.tex](PAPER.tex) | `4dee026e19fb2d4e58423af451f2bb4b8ad74ddc3541f397505605b20cef1a68` |
| [verify_r3.py](verify_r3.py) | `018863cd04100c5547e61b9b5b2e3b48aec1c56d4b58bbb36388574da93eea9b` |
| [VERIFICATION.txt](VERIFICATION.txt) | `10eb5d1ab8201a9831dd1364afe9ff3f062997239e0c5916c06c7fdf96e5936a` |
| [R3_REPORT.md](R3_REPORT.md) | `f6c87bfaa734da805c8d7faf0b71f285559a6e9763811b7a4bcd1d321972bb50` |
| [R3_REFEREE_AUDIT.md](R3_REFEREE_AUDIT.md) | `6366b671ad590e0c86fffc823460e9c3f1cace36b3e9b2c376b52614accef0c9` |
| [metadata.json](metadata.json) | `5ffd8346bdaf9278b535349f9bb6e5c1633da821b005ba4abd0c13c82a659faa` |
