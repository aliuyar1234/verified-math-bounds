# Fuglede’s Conjecture on Cyclic Groups of Orders $p^n m$ and $p^n q^a m$

**Ali Uyar** · Harmonic Analysis & Number Theory · 2026-12-12

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [10.5281/zenodo.25109611](https://doi.org/10.5281/zenodo.25109611) · [Web](https://aliuyar.dev/math/fuglede-cyclic-groups-pnm-lean4/)

A set is spectral if it has an orthogonal basis of characters. It tiles if translates of the set cover every group element exactly once. Throughout, the sets are nonempty.

## Results checked in Lean 4.34.0

- **Theorem A** (`theoremA`) extends the [square-free result of Tan and Zhang](https://arxiv.org/abs/2610.02218). For prime $p$, $n\ge1$ and square-free $m$ coprime to $p$, spectrality and tiling are equivalent in $\mathbb Z_{p^n m}$. Every spectral size divides the order.
- **Theorem B** (`theoremB`) gives the equivalence at size $p^v s$ in $\mathbb Z_{p^n st}$ for prime $p$, $0\le v\le n$, positive $s,t$, $\gcd(s,t)=\gcd(p,st)=1$ and $2^{v_2(t)}<p$. Both members of a spectral pair project injectively modulo $p^n s$ and their images form a spectral pair (`theoremB_projection`).
- **Theorem C** (`theoremC`) concerns $\mathbb Z_{p^n q^a m}$ with distinct primes $p,q$, $n,a\ge1$ and square-free $m$ coprime to $pq$. Every tile is spectral without a prime-size condition (`theoremC_tile_to_spectral`). For the converse, $p$ is odd and $p>\gcd(2,m)q^{a-1}$ for odd $q$, or $p>2^a$ for $q=2$.

In each equivalence, the spectrum alone determines a common tiling complement for the fixed factorization. The construction fixes digits corresponding to pure prime-power zeros of the spectrum. See [the definitions](lean/FugledeCyclic/Defs.lean), [all nine signatures](lean/Verify.lean) and [the proof map](lean/LEAN_REPORT.md).

## Reproduce

From this directory, run the exact finite checks with Python 3.10 or later. They use the standard library and are independent of the Lean proof.

```sh
python3 -B verify_r2.py
```

With Elan installed, reproduce the recorded Lean checks using the pinned toolchain and Lake manifest.

```sh
cd lean
shasum -a 256 -c evidence/sources.sha256
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean evidence/AuditAll.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v \
  FugledeCyclic.TheoremsAB FugledeCyclic.Projection FugledeCyclic.Size \
  FugledeCyclic.ForwardC FugledeCyclic.TheoremC
```

The 64 Lean files contain 5,213 lines including the top-level import and two verification files. The [build](lean/evidence/build-time.txt) took 414 seconds with zero warnings. The [source scan](lean/evidence/source-check.txt) found zero `sorry` and zero `native_decide`. The [audit](lean/evidence/all-axioms.log) covers 315 named declarations in 61 proof modules. All nine public declarations use exactly `[propext, Classical.choice, Quot.sound]`. The [kernel replay](lean/evidence/kernel-replay.log) exited 0 for the five modules containing those declarations, using their imported environments.

## Scope and provenance

The unrestricted converse for two arbitrary repeated primes, the general problem with three or more repeated primes and Fuglede’s conjecture on the real line remain outside this proof. This preprint awaits independent human peer review.

AI coding agents operated by Ali Uyar assisted with the proof, code, internal audit and manuscript. The [research report](R2_REPORT.md) and [internal referee audit](REFEREE_AUDIT.md) are preserved byte for byte, including historical local links and statements predating the Lean proof. The [Lean report](lean/LEAN_REPORT.md) records the subsequent formal verification.

## SHA-256

The [full Lean manifest](lean/evidence/sources.sha256) covers every Lean source and the pinned configuration.

| File | SHA-256 |
| --- | --- |
| [PAPER.pdf](PAPER.pdf) | `3bdbb1daffd5d49eefcaba7e0032a688c36a42bd96110f9c6ec828d6a4fe5f9d` |
| [PAPER.tex](PAPER.tex) | `8c247c97493cc6e85493a16c1163164db43e5ac40c5efdb36681391df3920e6f` |
| [R2_REPORT.md](R2_REPORT.md) | `f42c0c0f0fa130f1eb92e12973f21cb6f9dcd3c29362d22e30330dbbb3bc9e87` |
| [REFEREE_AUDIT.md](REFEREE_AUDIT.md) | `377c7fd807d5ab8a6e4911dbb4fb243a4548e5ca87ce133d8aad3dad659d59f1` |
| [verify_r2.py](verify_r2.py) | `e5490f1adbcabc022443a9ce442713a39d7668a1fdf9a0a58057da094e047498` |
| [lean/LEAN_REPORT.md](lean/LEAN_REPORT.md) | `0b4dd3bb247fe06a364bef372d74ca4236207f84dec592494e2c0d7b7e1ce429` |
| [lean/Verify.lean](lean/Verify.lean) | `a5bc726967e6677a55e039f8c2714f81c29db90c45257643c37a02432316bf91` |
| [lean/FugledeCyclic/Defs.lean](lean/FugledeCyclic/Defs.lean) | `128d0cce8ec5d9abb1dd88c9399ea786fe4b80f1e81a50e5fb1d5be200d76b0b` |
| [lean/evidence/sources.sha256](lean/evidence/sources.sha256) | `ad4a109fe9c2099d2e78f090845bed61f130d1bd065b138728264e08e6fc28a1` |
| [lean/evidence/kernel-replay.log](lean/evidence/kernel-replay.log) | `b7516ce3fb89583aa26eb4ca7479998f6fce5d57445d5e2d2b57d424adbd9ec0` |
