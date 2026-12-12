# The Herzog–Schönheim Conjecture for Groups with at Most Five Prime Divisors

**Ali Uyar** · Independent Researcher, Austria · [ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [Website](https://aliuyar.dev/math/herzog-schonheim-five-primes/) · [Zenodo 10.5281/zenodo.25122864](https://doi.org/10.5281/zenodo.25122864)

**Theorem 94.** For a finite group whose order has at most five distinct prime divisors, every partition into at least two left cosets repeats a subgroup index. There is no restriction on prime exponents or nonsolvable layers.

**Corollary 94.1.** If any group admits a finite nontrivial coset partition with distinct indices, the quotient by the intersection of the subgroup cores is finite and its order has at least six distinct prime divisors. The general [Erdős problem 274](https://www.erdosproblems.com/274) remains open.

## Proof and review

The classification-free argument uses Theorem 49 for four primes and Theorem 33 with Corollary 49.1 for the large fifth prime. Theorems 53, 54, 60 and 90 reduce the remaining cases to 11 and 13 over 2, 3, 5 and 7. Theorem 94 bounds the mass lost at index 504 in each A₇ factor. The bounds add to 499/500 of the positive active mass, a contradiction.

AI coding agents operated by Ali Uyar assisted with mathematical development, computation, testing and exposition. The independent adversarial [AI audit](R2_REFEREE_AUDIT.md) returned **SOUND (NO ERRORS FOUND)** for the source proof of Theorem 94 and Corollary 94.1. Exact Python calculations check finite statements. The general proof is written mathematics. No Lean formalization exists for this work. Independent human peer review is pending.

[Edited proof notes](R2_REPORT.md) include only material for the prime bound, ending with the corollary at original line 3521. The [first-stage report](R1_REPORT.md) is a historical input. The paper supersedes its discussion of open cases. The audit excerpt retains the original line references and both independent code appendices. Its verdict predates the editorial changes. The unchanged programs also execute ancillary calculations outside this paper. No broader theorem is claimed or certified here.

## Reproduce

From this directory use Python 3.10 or later with assertions enabled and only the standard library. The main program launches five subprocesses by default. Set `HS_SERIAL=1` for sequential execution.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify_r2.py
python3 -B verify.py
python3 -B check_binary.py
```

The publication replay used CPython 3.14.9. Both original programs exited 0 with empty stderr. Wall time depends on the machine.

| Program | Seconds | Stdout bytes | Stdout SHA-256 |
|---|---:|---:|---|
| `verify_r2.py` | 11.164 | 9368 | `f476772de68af42e14b5f51e09e15ccca08a6a9d2291c0032a75326bb0dc5d0c` |
| `verify.py` | 3.348 | 2848 | `42ef16b4d26d69dcff0322a5f70bedb192118e2c0b948e9abfb7b54f19c409d5` |

The main digest matches the audit replay. The supplementary `check_binary.py` checks the 32 nonempty antichains of Lemma 96 directly and exited 0. Both independent Python appendices in the audit also replayed with exit 0. To rebuild the PDF, run `tectonic PAPER.tex`. PDF timestamps may change.

## SHA-256

| File | SHA-256 |
|---|---|
| [PAPER.pdf](PAPER.pdf) | `3f0f12d147efc57ac84f7151a9a91549deab5e13ffae4a9177f7c346ac96a0d0` |
| [PAPER.tex](PAPER.tex) | `105abfb31caecd6c85b7b6fac8b53ec2952037a47a07117820c531516b51c144` |
| [R1_REPORT.md](R1_REPORT.md) | `21e2950789d0876cbe8c864f051294cd168103948ff26c9db5647152a08841e0` |
| [R2_REFEREE_AUDIT.md](R2_REFEREE_AUDIT.md) | `af8a034aaa5b8f4579aa8d26f0d92a6ac91571846e9f823e5b691c2c1bab3d64` |
| [R2_REPORT.md](R2_REPORT.md) | `762ec51dcebcba4931e479287116635f1d29e2e20a5d0be24c5e1ffec985fc1e` |
| [check_binary.py](check_binary.py) | `769694107258d4e5697b55321a75a28ac66e2733448eda1bde0cd5df2bc15e85` |
| [metadata.json](metadata.json) | `830513a74723fc23ea8a6c28f242762b212942f66b5d0d24e7ab75bce97f4dc5` |
| [verify.py](verify.py) | `0389b8ede35ce0a91075649ad7de368a70a4a23aa9ac65caa6e2db6541ebda56` |
| [verify_r2.py](verify_r2.py) | `5b8e739293b5562e905e10803bafaf966ceef0b620aff3bd252e2c09ad29e2d8` |
