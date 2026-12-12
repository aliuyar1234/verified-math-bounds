# Fourier Entropy and Influence on Product Spaces: Weighted Thresholds, Transfer, and Spectral-Superset Counterexamples

Ali Uyar · [ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · 12 December 2026 · v2

[Paper](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Zenodo DOI 10.5281/zenodo.25126903](https://doi.org/10.5281/zenodo.25126903) · [Project page](https://aliuyar.dev/math/fourier-entropy-influence-product-spaces/)

For any weighted threshold of independent signs, the corrected nonempty Fourier entropy in bits satisfies **ℋ⁺ ≤ (35/4)(D − V)**, where D is spectral influence and V is variance. No lower bound on the smaller input probability is required. The estimate answers [Shmalo’s October question, §9.2](https://arxiv.org/pdf/2610.16069v1#page=36).

- **Regular gates.** Sections 3.5–3.6 and 7.2 combine a fair gap bound and a two-term estimate. On the fair cube the ordinary H/I bound is log₂(24 + 2e) < 4.88. This improves the ordinary corollary of Theorem A. Its stronger denominator Dₘᵢₙ is a separate question.
- **Transfer and composition.** A corrected bound C ≥ 7.5 on every fair restriction gives C + 17/8 on products. Section 4.4 handles disjoint composition. Sections 5–9 cover bounded overlap, read-r formulas and branching programs under the stated path and sign conditions.
- **Spectral supersets.** Section 7.12 refutes [Shmalo’s endpoint bound, §4](https://doi.org/10.5281/zenodo.24144341). The ratio M/I is unbounded on monotone read-once trees, positive weighted thresholds and monotone read-two formulas. The integrated criterion survives.
- **AG(2,3).** Section 10 gives conditional ceilings of 6.521851213013, 6.52185121313 and 6.521851272 for the three specified recursive classes. These do not change the universal lower-bound record.

The general Friedgut–Kalai conjecture remains open. This preprint awaits independent human peer review. AI coding agents operated by Ali Uyar assisted with the proofs, code and exposition.

## Five results checked in Lean 4.35.0

All five [statements](lean/Challenge.lean) have complete [proofs](lean/Solution.lean). The [verification report](LEAN_STATUS.md) links to the build, axiom audit and kernel replay. The [source archive](track184-lean-complete.zip) contains 84 Lean files (11,463 lines) and the project pins. There are no proof placeholders or extra axioms.

- `weightedProduct` and `weightedTree` prove the 35/4 bound for signed weighted thresholds and trees on disjoint inputs, including deterministic coordinates.
- `ordinaryFair` gives H ≤ log₂(24 + 2e) I for one fair threshold, with H < 4.88 I when I > 0.
- `transfer` takes a corrected bound C on every fair restriction, including the original function, to max(C, 15/2) + 17/8 for arbitrary product laws.
- `no_endpoint_constant` proves `endpoints` for all three families.

The wider regular-gate, overlap, branching-program and affine-plane results require separate review. The [standalone Comparator project](https://github.com/aliuyar1234/fourier-entropy-influence-lean4) has an independent statement file for the same five theorems.

## Reproduce

With Lean 4.35.0 and the pinned Mathlib revision, run

```sh
(
  cd lean
  export LEAN_NUM_THREADS=3
  shasum -a 256 -c ../evidence/sources.sha256
  lake exe cache get
  lake build
  lake env lean Verify.lean
  lake env leanchecker -v FEI Challenge Solution Verify
)
```


From this directory with Python 3.10 or later and assertions enabled, run

```sh
python3 -B verify_final.py > replay.txt
diff -u VERIFICATION.txt replay.txt
```

The staged verifier exited 0 with Python 3.14.9. It uses only the standard library, exact integers and fractions, and outward intervals with at least 144 binary fractional bits. This describes the mesh precision. Finite checks include scalar inequalities, matrix certificates, finite searches and examples. The analytical arguments require separate mathematical review. To rebuild the PDF, run `tectonic PAPER.tex`.

[The detailed report](FINAL_REPORT.md) includes the revised arguments. [The independent adversarial AI audit](FINAL_REFEREE_AUDIT.md) records the original objections, original hashes and replay code. Its separate diagnostics require NumPy. Both fuzz batches were replayed, covering 11,943 + 875 = 12,818 test cases. The examples can repeat and cannot certify a theorem in arbitrary dimension.

All five groups of corrections were applied and rechecked. They address zero reference weights in (S3), the regular row yielding 35/4, the XOR moment charge, three directed arithmetic checks and five example thresholds. The audit’s original line references predate the edits.

## SHA-256

| File | SHA-256 |
| --- | --- |
| [PAPER.pdf](PAPER.pdf) | `e385f1b901c41f79046268ee3f84e95bcc5bca96121d9e57652224ff69e35751` |
| [PAPER.tex](PAPER.tex) | `b703e1d40b00d10f2a94386661124693f5b30b6cfc28b4eff904c0cf851aa7ad` |
| [LEAN_STATUS.md](LEAN_STATUS.md) | `755d957289be3dbc623c51a406a9176f1183f43d70463afec07c83b367324334` |
| [track184-lean-complete.zip](track184-lean-complete.zip) | `8c8b7dcb2cc268f9836f5aeb98589c85394ce17627c9fc2fd21f5b9e3b7c0ffa` |
| [verify_final.py](verify_final.py) | `c465a6f04a6d845e0b1d5675a5751fff3ab53f74b2eea64ee2d76585ce938999` |
| [VERIFICATION.txt](VERIFICATION.txt) | `52ec33f33fc41af1977d2089fee2a0099feef60c6bfb8bd607620c9a97716680` |
| [FINAL_REPORT.md](FINAL_REPORT.md) | `9f92b0663136058ef71bbc5d8a4b680deeb3910603f615a72050dd3e366bbfed` |
| [FINAL_REFEREE_AUDIT.md](FINAL_REFEREE_AUDIT.md) | `5a37b384c9221fac199bb8da842991fb8e3972e1e97f79963b573839e7615549` |
| [metadata.json](metadata.json) | `16786e912489bd027872a3a775ac5751720408d6a9dc884350a4acec177caec9` |
