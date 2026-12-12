# Seventy-Two Points Force a Convex Heptagon

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI 10.5281/zenodo.25128413](https://doi.org/10.5281/zenodo.25128413) · [Author page](https://aliuyar.dev/math/erdos-szekeres-es7-72/) · [Lean source](lean/) · [Proof plans](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/es7-72-v2-lean4) · [Certificate release](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/es7-72-v1)

Every set of 72 points in the plane with no three collinear contains seven in convex position. The heptagon may contain other points. Together with the classical 32-point construction this gives **33 ≤ ES(7) ≤ 72**. The upper endpoint is nine below the 81 in [Michael Schroeder’s September 2026 preprint](https://doi.org/10.5281/zenodo.22842891). Whether 33 suffice remains open.

[Lean 4.35.0 verifies the upper bound end to end](LEAN_STATUS.md). [`ES7.erdos_szekeres_seven`](lean/ES7/Encoded.lean#L68) assumes only the size and general position of the input set. It produces seven points satisfying Mathlib’s `ConvexIndependent ℝ`. The kernel checks the geometry, 1,179,825 retained clauses and 3,750,501 derived clauses in 21 refutations.

Project from one hull vertex and process the remaining points from right to left, keeping each point unless it completes a six-cup. At most 46 points are kept. Five retained witnesses for every rejection limit the rejected class to 24. A set avoiding a convex heptagon therefore has at most 1 + 46 + 24 = 71 points. The separate bound D₇ ≤ 28 concerns residual sets without those witnesses.

## Reproduce

### Lean proof of ES(7) ≤ 72

Download the [proof plans](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/es7-72-v2-lean4) or the [identical Zenodo archive](https://zenodo.org/records/25128413/files/es7-72-lean4-plans.tar.gz?download=1). From the `lean/` directory, verify the archive **before** extracting it. Then check each of the 63 files and run the proof.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/es7-72-v2-lean4/es7-72-lean4-plans.tar.gz -o es7-72-lean4-plans.tar.gz &&
printf '%s  %s\n' 213f6b8c483ea361461946f63739e9d7583de9d527881086350547db3baa3ffb es7-72-lean4-plans.tar.gz | shasum -a 256 -c - &&
tar -xzf es7-72-lean4-plans.tar.gz &&
shasum -a 256 -c inputs.sha256 &&
scripts/check
```

Use zsh, Python 3.10+ and Elan with Lean and Mathlib v4.35.0. If a ZIP extractor drops executable permissions, run `chmod +x scripts/build-cases scripts/build-project scripts/check scripts/replay-cases` first. Allow about 55 GiB for the compiled certificate modules alone, plus space for dependencies and the extracted plans.

[Verification record](LEAN_STATUS.md) · [Proof structure and optional regeneration](lean/README.md). The build completed without warnings. `Verify.lean` audited 5,042,269 declarations. The theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`. Independent kernel replay passed all 233 modules (8,958 source lines) in 55 minutes 23 seconds.

### Separate Python and C++ replay

Use Python 3.10 or later, the standard library and a C++17 compiler named `c++`. From this Git directory, fetch the archive and extract only the proofs, leaving the tracked code and manifest in place.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/es7-72-v1/es7-72-certificates.tar -o es7-72-certificates.tar &&
printf '%s  %s\n' f73e0c828ca295cfdfb1aec71c31ac5375a9fd96618d64d6ab47165bba3f77d7 es7-72-certificates.tar | shasum -a 256 -c - &&
tar -xf es7-72-certificates.tar $(awk '{print $2}' SHA256SUMS) &&
shasum -a 256 -c SHA256SUMS &&
python3 -B verify_r2.py
```

Alternatively, extract the [same self-contained archive on Zenodo](https://zenodo.org/records/25128413/files/es7-72-certificates.tar?download=1) into a fresh writable directory. It contains the [manifest](SHA256SUMS), all 63 compressed proofs, the Python driver and generators, two C++ checkers, model data and code license. The separate [source ZIP](https://zenodo.org/records/25128413/files/erdos-szekeres-es7-72-artifacts.zip?download=1) contains the manuscript, reports, replay logs, manifest and code. To verify offline from the extracted certificate directory, run the following commands.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify_r2.py
python3 -B verify_r2.py --audit
```

The last command repeats the replay using both [watched literals](r2_rup.cpp) and an [independent bitset implementation](r2_bitverify.cpp). It also runs positive controls and corruption tests. No SAT solver is needed. The [driver](verify_r2.py) regenerates the source clauses. Each proof ends in the empty clause.

| Tests | Certificates | Derived RUP clauses |
|---|---:|---:|
| T24 | 1 | 1,070,996 |
| H12 and K10 | 2 | 8,550 |
| F3–F11 | 9 | 2,119,157 |
| J1–J9 | 9 | 551,798 |
| **Main upper bound** | **21** | **3,750,501** |
| B26 and D29 | 2 | 2,500,971 |
| Other structural tests | 40 | 2,055,295 |
| **Full replay** | **63** | **8,306,767** |

On 12 December 2026 the [clean replay](REPLAY.txt) exited 0 in 170.75 seconds. The [audit replay](REPLAY_AUDIT.txt) from a fresh extraction of the tar archive exited 0 in 235.77 seconds. Both used Python 3.14.9 and Apple Clang 21.0.0 on arm64. Every certificate passed both engines in audit mode. The driver also checked integer examples and the two 24-point obstructions and both trailing-point cases. Times depend on the machine.

## Referee correction and attribution

The [research report](R2_REPORT.md) preserves the argument as audited, with portable paths. Use the paper for the corrected proof. The [independent adversarial AI audit](R2_REFEREE_AUDIT.md) returned **MINOR_FIXABLE_GAP**. The correction is in Lemma 3.3, after $Cwt_1<0$.

If $w<V$, the four-cap $ABCw$ cannot extend to any later point of the prefix. Thus $t_1>V$, since $Cwt_1<0$, and $CwV>0$. Consequently $m(w,V)>m(C,w)>m(w,t_1)$. Since $w<V<t_1$, the weighted mean identity gives $m(V,t_1)<m(w,t_1)<m(t_1,t_2)$. Hence $V,t_1,t_2,t_3,t_4$ is a cup. The same conclusion holds directly when $w=V$.

This supplies $Vt_3t_4>0$ before using the four-cup ending in $FV$. The main bound needs only the last-position case $w=V$. The stronger three-position assertion also yields 42 in the noncrossing case. No certificate changes were needed.

Schroeder writes $M_7(5,6)$ with the forbidden cap length first. We write $B_7=M_7(5,6)$ and introduce $B'_7,T,Z$ locally. His Theorem 5.2 gives $B_7=25$, Lemma 5.4(i) bounds through points by 13, Lemma 5.4(ii) gives $Z\le19$, and Corollary 5.5 gives the twenty-starter consequence. The manuscript gives independent arguments and certificates, including the sharp terminal values $T=23$ and $Z=19$ and the equality $B'_7=B_7=25$.

## Verification boundary

AI coding agents operated by Ali Uyar assisted with proof development, formalization, testing, implementation and exposition. An independent AI audit reported MINOR_FIXABLE_GAP. Lemma 3.3 includes the missing slope argument. The audit records 1,510 rejected mutations of F3 and J1. Specifically, both checkers rejected every single source deletion and sign flip tested in those two streams. The audit also records a third checker accepting all 63 proofs. That implementation and the exhaustive mutation harness were separate experiments. The distributed `--audit` command runs its own tests.

Lean verifies the upper bound. The classical lower bound lies outside this formalization. The other 42 streams support separate auxiliary claims checked by the Python driver and two C++ engines. The Lean proof does not depend on them. Independent human peer review is pending. No claim of priority is made.

The preprint is available under CC BY 4.0. The checker and generator code is [MIT licensed](LICENSE). The proof plans and compressed certificates are hosted on Zenodo and GitHub Releases and excluded from Git history.

## SHA-256

| File | SHA-256 |
|---|---|
| es7-72-lean4-plans.tar.gz | `213f6b8c483ea361461946f63739e9d7583de9d527881086350547db3baa3ffb` |
| es7-72-certificates.tar | `f73e0c828ca295cfdfb1aec71c31ac5375a9fd96618d64d6ab47165bba3f77d7` |
| PAPER.pdf | `aed3cfd65ca5f576eafeeae225ae99c912a110f4c58e27ee88debea13e6bf6b5` |
| PAPER.tex | `c4016d5a931b3d2db7e44c0d2a6657257b5732a42e92a9394ad13f0a5f6e6905` |
| metadata.json | `743316a9340089782c249e0ed5d2158f2cfdb31498ab8e62521c598833bf1afa` |
| SHA256SUMS | `2b4a5a583a66a8f830a619aaf922b04347710d122b1c779cd7f56cf1f570220f` |
| verify_r2.py | `cbddb542d7dab590bef3cec3d87708f1e448718f734c9678faec1b806da851df` |
| r2_rup.cpp | `a5316de72a33ee0fe39104d04c2c3f3105dbd6b2c474f0046c8f149a62c6c528` |
| r2_bitverify.cpp | `872b534e6d0ed1e09096562cac0e66098abbc30b880c88e2ce47c93300746e52` |
| R2_REPORT.md | `1e546c522e1567f00efc3761f12d70e0ed52ee1e3f8bdc4a47f8ffffd9b1c939` |
| R2_REFEREE_AUDIT.md | `9d44d2f56206be3b550c31a820924f1d1fa782fbe218e1ee393e170b00c4fc9f` |
| REPLAY.txt | `d75750954a3254473d7206e9ed54831150d1b4142089e5753b931bc2a47ca674` |
| REPLAY_AUDIT.txt | `1534c6a3bc60a139a877837e3656f19bd3cc3b702e917f150659a1392d633c75` |
