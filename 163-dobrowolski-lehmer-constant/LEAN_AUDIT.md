# Track 163 Lean audit

**Lean 4.34 verifies all three all-degree statements.** For every eligible irreducible integer polynomial of degree $d\ge2$, write $B(d)=(\log\log d/\log d)^3$. The checked results give $\log M(P)>0.66012\,B(d)$ and $M(P)>1+0.66190\,B(d)$. The logarithmic bound also holds for the primitive integral polynomial of each eligible nonzero algebraic number that is not a root of unity.

The three headline statements are in [Main.lean](lean/Dobrowolski/Main.lean). They use the actual degree of the input polynomial and the primitive integer minimal polynomial of an algebraic number. The unchanged acceptance file applies each theorem at its full type and asks Lean for its axioms. [Verify.lean](lean/Verify.lean)

## Final verification, 5 December 2026

All commands ran in `163-dobrowolski-lehmer-constant/lean/` against the same compiled source tree. Lean 4.34.0 used Mathlib v4.34.0 at commit `5ed2965256430c3649e86755f9576b54eca72435`. The build used three Lean threads. The acceptance check and the independent invocation of Lean's kernel replay tool used two.

| Gate | Exit | Result |
|---|---:|---|
| Project source scan | 0 | All 126 Lean source files, including the acceptance file, passed. |
| Default Lake build | 0 | 9,049 jobs in the build graph, zero warnings. |
| Unmodified `Verify.lean` | 0 | All three examples type-checked. All three named theorems report exactly the three permitted axioms. |
| `leanchecker -v Dobrowolski` | 0 | Replayed all 125 compiled project modules. The module list matches the source tree exactly. |

### Project source scan

The scan covers every project-owned Lean source, including the ten adapted harmonic modules. Lake's generated files and external packages live under `.lake/`.

```sh
python3 -B - <<'CHECK'
from pathlib import Path
import subprocess
import sys

tokens = ("sorry", "admit", "axiom ", "native_decide", "implemented_by", "unsafe",
          "opaque ", "partial ", "extern ", "LC.Proof")
files = sorted(Path(s) for s in subprocess.check_output(
    ["rg", "--files", "--hidden", "-g", "*.lean", "-g", "!.lake"], text=True).splitlines())
hits = [(p, i, t) for p in files for i, line in enumerate(p.read_text().splitlines(), 1)
        for t in tokens if t in line]
for p, i, t in hits:
    print(f"{p}:{i}: {t!r}")
print(f"Scanned {len(files)} Lean source files outside .lake. Forbidden occurrences: {len(hits)}")
sys.exit(bool(hits))
CHECK
```

```text
Scanned 126 Lean source files outside .lake. Forbidden occurrences: 0
```

### Default build

```sh
LEAN_NUM_THREADS=3 /Users/user/.elan/bin/lake build
```

```text
✔ [9039/9049] Built Dobrowolski.Certificates.Middle.Band5 (45s)
✔ [9040/9049] Built Dobrowolski.Certificates.Middle.Band4 (47s)
✔ [9041/9049] Built Dobrowolski.Certificates.Middle.Band3 (13s)
✔ [9042/9049] Built Dobrowolski.Certificates.Middle.Band2 (12s)
✔ [9043/9049] Built Dobrowolski.Certificates.Middle.Band1 (10s)
✔ [9044/9049] Built Dobrowolski.Certificates.Middle.Band0 (10s)
✔ [9045/9049] Built Dobrowolski.Certificates.Middle.Complete (8.4s)
✔ [9046/9049] Built Dobrowolski.Certificates.OrdinaryBank (87s)
✔ [9047/9049] Built Dobrowolski.Main (7.0s)
✔ [9048/9049] Built Dobrowolski (7.4s)
Build completed successfully (9049 jobs).
```

### Acceptance file and axiom lists

```sh
LEAN_NUM_THREADS=2 /Users/user/.elan/bin/lake env lean Verify.lean
```

```text
'Dobrowolski.dobrowolski_effective_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.dobrowolski_effective_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.dobrowolski_effective_algebraic_number' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Full kernel replay

```sh
LEAN_NUM_THREADS=2 /Users/user/.elan/bin/lake env leanchecker -v Dobrowolski
```

<details>
<summary>Complete output for all 125 modules</summary>

```text
replaying Dobrowolski.Primes
replaying Dobrowolski.DeterminantFactors
replaying Dobrowolski.Auxiliary.Bounds
replaying Dobrowolski.Auxiliary.Cells
replaying Dobrowolski.PoweredFactors
replaying Dobrowolski.TracePacking
replaying Dobrowolski.ReciprocalRadius
replaying Dobrowolski.Auxiliary
replaying Dobrowolski.Certificates
replaying Dobrowolski.Nonreciprocal
replaying Dobrowolski.PrimeBands
replaying Dobrowolski.MergedPairs
replaying Dobrowolski.TraceLength
replaying Dobrowolski.PrimeCountingData
replaying Dobrowolski.TraceCovolume
replaying Dobrowolski.Fischer
replaying Dobrowolski.TraceLattice
replaying Dobrowolski.PrimeEstimates
replaying Dobrowolski.Reduction
replaying Dobrowolski.PrimeIndexData
replaying Dobrowolski.TraceFloor
replaying Dobrowolski.RemainingCase
replaying Dobrowolski.PoweredPacking
replaying Dobrowolski.PackingVolume
replaying Dobrowolski.Packing
replaying Dobrowolski.GroupedBlocks
replaying Dobrowolski.GroupedProfile
replaying Dobrowolski.PairedProfile
replaying Dobrowolski.Signature
replaying Dobrowolski.TraceOrbit
replaying Dobrowolski.TailCell
replaying Dobrowolski.AlgebraicNumber
replaying Dobrowolski.ConfluentMinors
replaying Dobrowolski.PrimeContribution
replaying Dobrowolski.GramMerge
replaying Dobrowolski.PairLayout
replaying Dobrowolski.PackingGamma
replaying Dobrowolski.Spherical.Parameters
replaying Dobrowolski.Spherical.Upstream.Channels
replaying Dobrowolski.Spherical.Upstream.Transport
replaying Dobrowolski.Spherical.Upstream.Fischer
replaying Dobrowolski.Spherical.Upstream.Harmonics
replaying Dobrowolski.Spherical.Upstream.Jacobi
replaying Dobrowolski.Spherical.Upstream.Certificate
replaying Dobrowolski.Spherical.Upstream.Features
replaying Dobrowolski.Spherical.Upstream.Weights
replaying Dobrowolski.Spherical.Upstream.Operators
replaying Dobrowolski.Spherical.Upstream.Projection
replaying Dobrowolski.Spherical.Coefficients
replaying Dobrowolski.Spherical.Entropy
replaying Dobrowolski.Spherical.Uniform
replaying Dobrowolski.Spherical.Window
replaying Dobrowolski.Spherical.Floor
replaying Dobrowolski.Spherical.Ball
replaying Dobrowolski.Spherical.Trace
replaying Dobrowolski.ProfileBound
replaying Dobrowolski.OrderDiscriminant
replaying Dobrowolski.PlainProfile
replaying Dobrowolski.Certificates.MergedCell
replaying Dobrowolski.Certificates.GramLogs
replaying Dobrowolski.Certificates.Bridge
replaying Dobrowolski.Certificates.LogIntervals
replaying Dobrowolski.Certificates.Profile
replaying Dobrowolski.Certificates.LowCell
replaying Dobrowolski.Certificates.OrdinaryBank
replaying Dobrowolski.Certificates.Interpolation
replaying Dobrowolski.Certificates.Low
replaying Dobrowolski.Certificates.MergeCost
replaying Dobrowolski.Certificates.RationalLog
replaying Dobrowolski.Certificates.Middle.Profiles6
replaying Dobrowolski.Certificates.Middle.Profiles4
replaying Dobrowolski.Certificates.Middle.Profiles0
replaying Dobrowolski.Certificates.Middle.Profiles2
replaying Dobrowolski.Certificates.Middle.Profiles5
replaying Dobrowolski.Certificates.Middle.Profiles7
replaying Dobrowolski.Certificates.Middle.Profiles3
replaying Dobrowolski.Certificates.Middle.Complete
replaying Dobrowolski.Certificates.Middle.Costs
replaying Dobrowolski.Certificates.Middle.Profiles1
replaying Dobrowolski.Certificates.Middle.Band3
replaying Dobrowolski.Certificates.Middle.Band1
replaying Dobrowolski.Certificates.Middle.Band5
replaying Dobrowolski.Certificates.Middle.Band0
replaying Dobrowolski.Certificates.Middle.Band2
replaying Dobrowolski.Certificates.Middle.Band4
replaying Dobrowolski.Certificates.OrdinaryCell
replaying Dobrowolski.ReciprocalDescent
replaying Dobrowolski.PrimeIndexScan
replaying Dobrowolski.TraceFieldFloor
replaying Dobrowolski.GramVolume
replaying Dobrowolski.PairBounds
replaying Dobrowolski.OrbitDescent
replaying Dobrowolski.ExteriorPairs
replaying Dobrowolski.PoweredResultant
replaying Dobrowolski.OrdinaryPacking
replaying Dobrowolski.PrimeIndexBounds
replaying Dobrowolski.OrbitProfile
replaying Dobrowolski.Discriminant
replaying Dobrowolski.PrimeCountingBounds
replaying Dobrowolski.TailAnalysis
replaying Dobrowolski.PrimePrefixCalculus
replaying Dobrowolski.PrimeCountingBase
replaying Dobrowolski.OrdinaryProfile
replaying Dobrowolski.Frobenius
replaying Dobrowolski.PrimeBounds
replaying Dobrowolski.BlockFamily
replaying Dobrowolski.PrimeIndices
replaying Dobrowolski.Tail
replaying Dobrowolski.SignatureSlope
replaying Dobrowolski.GramOrthogonal
replaying Dobrowolski.SphericalCode
replaying Dobrowolski.Medium
replaying Dobrowolski.TraceField
replaying Dobrowolski.IntegralFactors
replaying Dobrowolski.Orbit
replaying Dobrowolski.Alternants
replaying Dobrowolski.Determinant
replaying Dobrowolski.PrimePrefixes
replaying Dobrowolski.Confluent
replaying Dobrowolski.TwoStep
replaying Dobrowolski.BlockAssembly
replaying Dobrowolski.PrimeTheta
replaying Dobrowolski.Main
replaying Dobrowolski.Weighted
replaying Dobrowolski
```

</details>

### Protected source fingerprints

| File | SHA-256 |
|---|---|
| `Verify.lean` | `d3c100ed347a09c789bac9dff14f204b17b15a33b55e2534967753c7f2b68582` |
| `Dobrowolski/Auxiliary.lean` | `11cddd2ff377e5330d22fa86aa84a1a45237ac1cfd2406067d51d6257b831955` |
| `Dobrowolski/Auxiliary/Cells.lean` | `d2716dedf5a679f64c1db8d04072a9972e34a62f721f462b403d6707e884d870` |
| `Dobrowolski/Auxiliary/Bounds.lean` | `0445ae9f2a20d2aa828538a9c2343e14309fd446e97e08f1adb2a3e3e704f123` |

## What the proof covers

For each polynomial, `Bounds` means both strict inequalities at its actual degree. The project uses the textbook root-product definition of Mahler measure. It proves equality with Mathlib's Mahler measure of the polynomial mapped to the complex numbers.

| Module | Checked mathematical content |
|---|---|
| `Reduction` | Endpoint coefficient bounds, strict positivity of the logarithmic measure for a nontorsion root, the degree-two case, and the nonincreasing degree majorant. |
| `Nonreciprocal` | Both requested inequalities for nonreciprocal units, and the reduction of all remaining cases to even reciprocal units. |
| `AlgebraicNumber`, `RemainingCase` | Clearing the rational minimal polynomial's denominators produces an irreducible integer polynomial with positive leading coefficient, the same degree, and the given root. Both algebraic-number inequalities hold unconditionally in odd degree. The remaining polynomial case implies them in every degree. |
| `Orbit` | Distinct powers of a nontorsion element cannot be related by a periodic conjugation. Class products preserve their Mahler factor. Equal products of equal-size classes force the representatives to have an equal positive power. |
| `Confluent` | The determinant for an arbitrary sequence of nodes, with repeated nodes evaluated by divided derivatives. A monic Newton basis makes the evaluation matrix triangular. |
| `Frobenius`, `Determinant` | A prime-power quotient of exponents gives a factor of the prime raised to the full degree in the integer characteristic-polynomial resultant. The entropy inequality removes the unknown fraction of off-circle roots once the determinant estimate is supplied. |
| `Discriminant` | For a monic trace polynomial, its reciprocal lift evaluates to $z^m T(z+z^{-1})$ for $z$ nonzero. Its absolute discriminant equals $\lvert\operatorname{disc} T\rvert^2\lvert T(2)T(-2)\rvert$. For integral coefficients and nonzero endpoint values this gives the discriminant floor $\lvert\operatorname{disc}T\rvert^2$. |
| `Auxiliary.Bounds`, `Auxiliary.Cells`, `Auxiliary` | The nine auxiliary polynomials satisfy both R2 inequalities on the entire nonnegative real axis. The certificate checks 391 accepted real intervals and 80 accepted absolute-coefficient intervals on [0,32]. A growth inequality covers the rest. |
| `Packing` | Blichfeldt's pointwise weight sum is at most one for every finite separated set in a real inner-product space. |
| `Primes` | The modulus-30 factorial weights take the values zero and one. The logarithmic factorial combination lies between $\psi(n)-\psi(\lfloor n/6\rfloor)$ and $\psi(n)$ for every natural number $n$. |

The circle estimate uses a different proof from R2. Let $Q=P(0)P^*$, $A=P+Q$, and $B=P-Q$. The polynomials $P$ and $Q$ have equal modulus on the unit circle. The parallelogram identity gives $2|A|^2|B|\le7|P|^3$ there. The constant term gives $M(A)\ge2$, and the nonzero integer polynomial $B$ has $M(B)\ge1$. Multiplicativity and comparison of circle integrals yield $8\le7M(P)^3$. This clears both requested constants.

## Phase 2 additions

The class-product descent is formalized in [OrbitDescent.lean](lean/Dobrowolski/OrbitDescent.lean). The theorem `descend_polynomial` constructs a monic irreducible integer polynomial with a nontorsion root and exactly the original Mahler measure. Its degree times the common class size equals the original degree. Every positive power of each descended root is distinct from the other powered nodes. One descent suffices because equal positive powers of two class products would put their representatives in the same original class. The theorem `reciprocalCase_of_separated` transfers bounds proved with the majorant back to the original degree.

[GramMerge.lean](lean/Dobrowolski/GramMerge.lean) proves Cauchy–Binet and the sharp radial inequality for a single derivative block. [GramOrthogonal.lean](lean/Dobrowolski/GramOrthogonal.lean) computes the determinant at one by finite differences and summation by parts. [GramVolume.lean](lean/Dobrowolski/GramVolume.lean) proves the binomial formula, the normalized product and the comparison of the Gram factors for two equal blocks.

[Alternants.lean](lean/Dobrowolski/Alternants.lean) proves the interlacing expansion and its per-variable degree bound for all complex nodes. [ConfluentMinors.lean](lean/Dobrowolski/ConfluentMinors.lean) uses Newton interpolation to prove the exact factorization for repeated nodes. The resulting [merged-pair theorem](lean/Dobrowolski/MergedPairs.lean) bounds the actual squared Gram volume by $|w-z|^{2r^2}|z|^{2r(N-2r)}G_{2r}(N)$ whenever $|w|\le 1\le |z|$ and $w\ne z$.

[TraceOrbit.lean](lean/Dobrowolski/TraceOrbit.lean) proves that each positive separated power keeps the degree, that its trace has half that degree, and that its minimal polynomial is the reciprocal lift of its trace polynomial. The theorem `powered_discr_floor` applies the discriminant inequality to these actual polynomials. [TraceField.lean](lean/Dobrowolski/TraceField.lean) proves that the positive powers generate the same trace field. [PoweredResultant.lean](lean/Dobrowolski/PoweredResultant.lean) proves $p^d\mid\operatorname{Res}(F_1,F_p)$ for the integer minimal polynomials themselves.

[TraceLength.lean](lean/Dobrowolski/TraceLength.lean) applies the nine auxiliary polynomials to the embeddings of an algebraic integer in a number field. The theorem `trace_length` gives the squared-length floor, including the ordinary floor from the integral norm. The theorem `exceptional_set` bounds the number of forbidden differences by 40 and proves symmetry under negation. [TracePacking.lean](lean/Dobrowolski/TracePacking.lean) constructs a 41-color bound when that exceptional set is used, proves the colored Blichfeldt weight inequality, and proves the measure comparison for an additive fundamental domain and the dot-product bound for the spherical lift.

[PackingVolume.lean](lean/Dobrowolski/PackingVolume.lean) integrates the exact Blichfeldt weight and proves the colored covolume bound. [PackingGamma.lean](lean/Dobrowolski/PackingGamma.lean) proves the required gamma inequality in every positive integer dimension. [SphericalCode.lean](lean/Dobrowolski/SphericalCode.lean) proves the finite-code spectral bound from positivity, the diagonal estimate and the energy of the harmonic layers. The imported harmonic construction realizes the layers, and the weighted-window argument bounds the top eigenvalue of their Jacobi matrix. [Finite spectral theorem](lean/Dobrowolski/Spherical/Upstream/Transport.lean) · [Window estimate](lean/Dobrowolski/Spherical/Window.lean)

[PrimeBounds.lean](lean/Dobrowolski/PrimeBounds.lean) bounds the modulus-30 factorial expression at every real argument at least 30 by its linear main term with absolute error at most $5(1+\log x)$. Its explicit upper bound for $\psi(x)$ has error $2(1+\log x)^2+20$ above the main term. [PrimeTheta.lean](lean/Dobrowolski/PrimeTheta.lean) proves $0.918x\le\theta(x)\le1.109x$ for every real $x\ge 1{,}048{,}576$. [PrimeEstimates.lean](lean/Dobrowolski/PrimeEstimates.lean) extends both inequalities to $x\ge 100{,}000$ using 32 certified intervals. The largest certified prime in that transition is 67,339.

[PoweredFactors.lean](lean/Dobrowolski/PoweredFactors.lean) gives the exact discriminant-and-resultant factorization of the determinant for the actual powered minimal polynomials. [IntegralFactors.lean](lean/Dobrowolski/IntegralFactors.lean) proves that each factor is at least one, with the stronger prime-power lower bound at exponents one and a prime. [BlockAssembly.lean](lean/Dobrowolski/BlockAssembly.lean) proves the ordinary upper estimate for the whole matrix. [OrdinaryProfile.lean](lean/Dobrowolski/OrdinaryProfile.lean) combines the two sides for arbitrary positive exponents and multiplicities.

[Medium.lean](lean/Dobrowolski/Medium.lean) proves both strict bounds unconditionally for the minimal polynomial of any nonzero algebraic integer whose conjugate powers are separated and whose log degree lies in the closed interval [80,466]. It proves the determinant hypothesis of the [middle-range certificate](lean/Dobrowolski/Certificates.lean) for the actual Mahler measure. Its 25 intervals use 4,977 primes through 48,383. Lean checks their primality, distinctness, logarithmic lower sums, mass sums and the strict inequalities.

[TraceLattice.lean](lean/Dobrowolski/TraceLattice.lean) computes the covolume of the scaled ring of integers. [TraceFloor.lean](lean/Dobrowolski/TraceFloor.lean) gives an explicit Blichfeldt log-discriminant floor with the actual number of real embeddings supplied. [TraceFieldFloor.lean](lean/Dobrowolski/TraceFieldFloor.lean) proves that the square of the same absolute trace-field discriminant bounds every powered minimal polynomial's absolute discriminant from below.

An earlier [86-cell table](lean/finite_cells.json) checks arithmetic and interpolation given affine inputs. Its [independent arithmetic replay](lean/check_cells.py) reports minimum coefficients 0.6601206145838951 and 0.6619252900567043. The final proof uses a separate set of cells that prove their affine inputs directly from polynomial discriminants. [Ordinary cells](lean/Dobrowolski/Certificates/OrdinaryBank.lean) · [Merged cells](lean/Dobrowolski/Certificates/Middle/Complete.lean)

[ExteriorPairs.lean](lean/Dobrowolski/ExteriorPairs.lean) pairs the exterior and interior roots by conjugate inversion. The off-circle count is twice the exterior count. Their logarithmic radii sum to log Mahler measure, and concavity bounds their combined logarithmic pair cost. [Signature.lean](lean/Dobrowolski/Signature.lean) constructs genuine real embeddings of the trace field, at least one per two unit-circle roots. [PoweredPacking.lean](lean/Dobrowolski/PoweredPacking.lean) combines these results with the lattice and order discriminant estimates. It proves the full Blichfeldt branch for each actual powered minimal polynomial as a function of its off-circle fraction.

[PrimeCountingBounds.lean](lean/Dobrowolski/PrimeCountingBounds.lean) proves both prime-counting barriers for every real argument at least 100,000. The finite anchor counts exactly 9,592 primes. [PrimeIndexBounds.lean](lean/Dobrowolski/PrimeIndexBounds.lean) proves the lower index estimate for every positive index and the upper estimate for every index from 100 on. The analytic upper proof starts at index 9,000. The finite checks use integer powers and binary logarithms. [PrimePrefixes.lean](lean/Dobrowolski/PrimePrefixes.lean) proves the lower sum of prime logarithms and the upper sum of the primes, including their explicit error terms, for every prefix size at least 100. [TwoStep.lean](lean/Dobrowolski/TwoStep.lean) proves the two-step determinant estimate for arbitrary nested prime prefixes starting from the actual minimal polynomials.

[TailAnalysis.lean](lean/Dobrowolski/TailAnalysis.lean) specializes the prime-prefix estimates to every prefix of at least 4,888 primes. [TailCell.lean](lean/Dobrowolski/TailCell.lean) bounds the two ceiling errors and substitutes the real parameters into the determinant. [Tail.lean](lean/Dobrowolski/Tail.lean) checks six ranges of log log degree, the last of them unbounded. It proves both constants for every separated orbit with log degree at least 466. Combined with the middle certificate, this gives every separated orbit with log degree at least 80.

## Completing the reciprocal case

The [reciprocal descent](lean/Dobrowolski/ReciprocalDescent.lean) returns a reciprocal orbit whose distinct conjugates have no equal positive powers. Its minimal polynomial has the original Mahler measure and degree no greater than the original degree. The [main proof](lean/Dobrowolski/Main.lean) applies the decreasing majorant to transfer both strict bounds back to the original degree.

The proof uses exponent one and prime exponents. The [merged determinant inequality](lean/Dobrowolski/ProfileBound.lean) specializes the confluent Gram estimate to these actual powered conjugates and keeps the discriminant of every column. The prime resultant between the original and prime-powered polynomials supplies the full arithmetic gain. [Prime contribution](lean/Dobrowolski/PrimeContribution.lean)

For the spherical bound, the project includes the finite-dimensional harmonic proof from OpenAI's *ten-proofs* at commit `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`. The ten source modules were extracted and adapted from Lean 4.32 to this project's Lean 4.34. The original source and the included Apache-2.0 license record the provenance. [Upstream theorem](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean#L35766-L35784) · [Local proof](lean/Dobrowolski/Spherical/Upstream/Transport.lean) · [License](lean/Dobrowolski/Spherical/Upstream/LICENSE)

The proof of the packing improvement builds a unit spherical code from each separated subset of a ball. It bounds code size by a binomial coefficient divided by an explicit spectral gap. A finite vector of integer weights gives a Rayleigh-quotient lower bound on the Jacobi matrix in every larger dimension. The certificates use quadratic weights in this window. One term of the binomial expansion supplies the entropy bound. The resulting discriminant inequality applies to the actual trace-field lattice and every powered minimal polynomial. [Ball embedding](lean/Dobrowolski/Spherical/Ball.lean) · [Spectral parameters](lean/Dobrowolski/Spherical/Parameters.lean) · [Entropy](lean/Dobrowolski/Spherical/Entropy.lean) · [Field floor](lean/Dobrowolski/Spherical/Floor.lean) · [Transfer to powered polynomials](lean/Dobrowolski/Spherical/Uniform.lean)

Here $x=\log d$ is the logarithm of the degree **after descent**.

| Range | Certificates or proof |
|---|---|
| $x\le 4.25$ | Ten ordinary determinant cells. |
| $4.25\le x\le 27$ | Forty-three merged determinant cells using 40 prime profiles. Eleven cells use the Blichfeldt floor and 32 use the spherical floor. |
| $27\le x\le 80$ | Four ordinary determinant cells. |
| $80\le x\le 466$ | Twenty-five two-step prime-prefix cells. |
| $x\ge 466$ | Six analytic ranges in $\log x$, including an unbounded final range. |

The merged certificates check their prime weights, arithmetic gains, Gram denominators, radial costs, field floors, intervals, and strict inequalities in Lean. The accompanying Python calculations select candidates. The final proof consumes the checkable integers and rationals stored in the Lean sources. [Cell soundness](lean/Dobrowolski/Certificates/MergedCell.lean) · [Rational logarithms](lean/Dobrowolski/Certificates/RationalLog.lean) · [Finite coverage](lean/Dobrowolski/Certificates/Middle/Complete.lean)

## Numerical checks

The original `python3 -B -u verify_r2.py` exited 0. Its elementary run accepted 3,125 finite cells. The lowest accepted log coefficient was 0.6601200543547456. The lowest accepted measure coefficient was 0.6619097725823007.

The numerical replay used the following input files.

| File | SHA-256 |
|---|---|
| R2_REPORT.md | `f62876a91923325f82e19ced1b168c00fe06acac4353e9b674f691891a61ae7a` |
| verify_r2.py | `d99cec6535ba3edf03f70171a5af82a1bd49abaa400b67355d4947145588d8be` |
| verify_r1.py | `922b57432eb4c47374cc6898e97e693e70b44d4173c8cad215bf2fa61700360a` |

The shortened tail starts at $x=\log d=466$. The script uses prefix sizes $\lceil 0.85t^2\rceil$ and $\lceil 1.25t^2\rceil$, where $t=x/\log x$. It recomputes the elementary prefix errors at the smaller endpoint and checks rational intervals in $y=\log x$. Integer 466 is the first passing start for this profile, grid, and error estimate. The prefix inequalities for the primes and the determinant bound are mathematical inputs. [Tail calculation](lean/check_tail.py)

For a candidate start $x_0$, the script takes $t_0=x_0/\log x_0$ rounded down and $s_0=\lfloor0.85t_0^2\rfloor$. Write $V=\log s_0$. The error bounds in R2's summation of its prime-index estimates give, for $s\ge s_0$ and $W=\log s$,

$$
\Theta_s\ge s(W+\log W-c),\qquad P_s\le 0.55s^2(W+\log W-d),
$$

where the script rounds $c$ up and $d$ down from

$$
c=1+\log(1.247)+2/V+\log(V)/\sqrt{s_0},\qquad
d=1.15-2(V+\tfrac12\log V)/s_0-55001/(0.55s_0^2).
$$

The script checks the monotonicity conditions at each interval endpoint. It uses one final unbounded interval for $y\ge10$. This changes the prefix error bounds and the profile used for the tail. [Original prime estimates](R2_REPORT.md)

Replaying R2's middle-range procedure with its upper endpoint set to 466 gave 0.7771053805824129. A sieve through 72,000 contained 7,128 primes and sufficed for that bridge. R2's separate proof of its prime estimates still uses larger finite checks.

At degree 12,000, replacing the spherical contribution with the Blichfeldt branch of `packing` gave 0.6485624144875136 for the best of R2's witnesses. At 5,568 the same test gave 0.6514389963817653. The existing bank and Blichfeldt estimate do not certify 0.65 uniformly.

The fallback test substitutes the existing Blichfeldt expression in memory. It recomputes every profile score at each exact degree. Run this command in the track directory.

```sh
python3 -B - <<'PYTHON'
import verify_r2 as r

def blichfeldt(m):
    upper = r.L(m + 1)[1]
    return (r.U + r.L(314159, 100000)[0]
            - r.up(2*r.U + upper, m) - r.up(2*upper, m))

r.packing = blichfeldt
profiles = r.bank()
for d in (5568, 12000):
    best = max(r.bound(w, *r.L(d), False, d) for w in profiles)
    print(d, r.r1.decimal_string(best))
PYTHON
```

```text
5568 0.6514389963817653
12000 0.6485624144875136
```

The auxiliary certificate bounds each polynomial by rational Horner evaluation. It compares products of integer powers by cross multiplication. A degree-16 lower Taylor bound controls the exponential. Each midpoint joins two proved ranges. The logarithmic versions assume nonzero polynomial values, and the product versions also hold at zeros.

## Exact requested statements

The three examples below specify the acceptance criteria. Each example calls the named theorem at its full type. The algebraic-number example uses the primitive integer multiple of the monic rational minimal polynomial.

```lean
example (P : Polynomial ℤ) (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hpos : 0 < P.leadingCoeff)
    (hnt : ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    (66012 : ℝ) / 100000 * (Real.log (Real.log P.natDegree) / Real.log P.natDegree)^3 <
      Real.log (mahlerMeasure P) :=
  Dobrowolski.dobrowolski_effective_log P hirr hdeg hpos hnt

example (P : Polynomial ℤ) (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hpos : 0 < P.leadingCoeff)
    (hnt : ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z ≠ 0 ∧ ∀ k : ℕ, 0 < k → z ^ k ≠ 1) :
    1 + (66190 : ℝ) / 100000 * (Real.log (Real.log P.natDegree) / Real.log P.natDegree)^3 <
      mahlerMeasure P :=
  Dobrowolski.dobrowolski_effective_measure P hirr hdeg hpos hnt

example (α : ℂ) (ha : IsIntegral ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree) (hz : α ≠ 0)
    (hnt : ∀ k : ℕ, 0 < k → α^k ≠ 1) :
    (66012 : ℝ) / 100000 *
      (Real.log (Real.log (minpoly ℚ α).natDegree) / Real.log (minpoly ℚ α).natDegree)^3 <
      Real.log (mahlerMeasure (primitiveMinPoly α)) :=
  Dobrowolski.dobrowolski_effective_algebraic_number α ha hd hz hnt
```

<details>
<summary>Historical Phase 1 verification record</summary>


The following commands ran in `lean/` with Lean 4.34.0 and Lake 5.0.0. The dependency manifest pins Mathlib v4.34.0 at `5ed2965256430c3649e86755f9576b54eca72435`. The process environment set `LEAN_NUM_THREADS=2` for the final gates. Each exit code belongs to the command shown. The output blocks contain its combined standard output and standard error.

| Gate | Exit | Result |
|---|---:|---|
| Source scan | 0 | All local Lean files passed. |
| Project build | 0 | The default target compiled without warnings. |
| Three headline theorems | 1 | All three declarations are missing. |
| Kernel replay | 0 | The kernel replayed every compiled project module. |
| Axioms of the proved results | 0 | The listed results used only standard Lean axioms. |

### Mathlib cache

```sh
MATHLIB_CACHE_DIR="$PWD/.lake/cache" /Users/user/.elan/bin/lake exe cache get
```

Exit 0.

```text
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
No files to download
Already decompressed 8908 file(s)
```

### Forbidden source tokens

```sh
python3 -B - <<'PY'
from pathlib import Path
import subprocess
import sys

tokens = ("sorry", "admit", "axiom ", "native_decide", "implemented_by", "unsafe",
          "opaque ", "partial ", "extern ", "LC.Proof")
files = sorted(Path(s) for s in subprocess.check_output(
    ["rg", "--files", "--hidden", "-g", "*.lean", "-g", "!.lake"], text=True).splitlines())
hits = [(p, i, token) for p in files for i, line in enumerate(p.read_text().splitlines(), 1)
        for token in tokens if token in line]
for p, i, token in hits:
    print(f"{p}:{i}: {token!r}")
print(f"Scanned {len(files)} Lean source files outside .lake. Forbidden occurrences: {len(hits)}")
sys.exit(bool(hits))
PY
```

Exit 0.

```text
Scanned 16 Lean source files outside .lake. Forbidden occurrences: 0
```

### Project build

```sh
/Users/user/.elan/bin/lake build
```

Exit 0.

```text
✔ [3538/3545] Built Dobrowolski.Discriminant (105s)
✔ [3541/3551] Built Dobrowolski.RemainingCase (93s)
✔ [3564/3567] Built Dobrowolski.Auxiliary.Cells (261s)
✔ [3565/3567] Built Dobrowolski.Auxiliary (92s)
✔ [3566/3567] Built Dobrowolski (53s)
Build completed successfully (3567 jobs).
```

### Three headline declarations

```sh
/Users/user/.elan/bin/lake env lean Verify.lean
```

Exit 1.

```text
Verify.lean:10:2: error(lean.unknownIdentifier): Unknown identifier `Dobrowolski.dobrowolski_effective_log`
Verify.lean:17:2: error(lean.unknownIdentifier): Unknown identifier `Dobrowolski.dobrowolski_effective_measure`
Verify.lean:24:2: error(lean.unknownIdentifier): Unknown identifier `Dobrowolski.dobrowolski_effective_algebraic_number`
Verify.lean:26:14: error(lean.unknownIdentifier): Unknown constant `Dobrowolski.dobrowolski_effective_log`
Verify.lean:27:14: error(lean.unknownIdentifier): Unknown constant `Dobrowolski.dobrowolski_effective_measure`
Verify.lean:28:14: error(lean.unknownIdentifier): Unknown constant `Dobrowolski.dobrowolski_effective_algebraic_number`
```

### Kernel replay of the compiled project modules

```sh
/Users/user/.elan/bin/lake env leanchecker -v Dobrowolski
```

Exit 0.

```text
replaying Dobrowolski.Primes
replaying Dobrowolski.Auxiliary.Bounds
replaying Dobrowolski.Auxiliary.Cells
replaying Dobrowolski.Auxiliary
replaying Dobrowolski.Nonreciprocal
replaying Dobrowolski.Reduction
replaying Dobrowolski.RemainingCase
replaying Dobrowolski.Packing
replaying Dobrowolski.AlgebraicNumber
replaying Dobrowolski.Discriminant
replaying Dobrowolski.Frobenius
replaying Dobrowolski.Orbit
replaying Dobrowolski.Determinant
replaying Dobrowolski.Confluent
replaying Dobrowolski
```

### Axioms of the proved results

```sh
/Users/user/.elan/bin/lake env lean --stdin <<'LEAN'
import Dobrowolski
#print axioms Dobrowolski.one_lt_measure_of_nontorsion_root
#print axioms Dobrowolski.profile_lt_one_twentieth
#print axioms Dobrowolski.majorant_antitone
#print axioms Dobrowolski.bounds_degree_two
#print axioms Dobrowolski.bounds_of_large_coefficient
#print axioms Dobrowolski.bounds_of_nonreciprocal_unit
#print axioms Dobrowolski.bounds_of_odd_degree
#print axioms Dobrowolski.all_degrees_iff_reciprocal_case
#print axioms Dobrowolski.algebraic_bounds_of_odd_degree
#print axioms Dobrowolski.primitiveMinPoly_spec
#print axioms Dobrowolski.algebraic_bounds_of_reciprocal_case
#print axioms Dobrowolski.exponents_eq_of_periodic_conjugates
#print axioms Dobrowolski.torsion_of_equal_class_products
#print axioms Dobrowolski.class_mahler_factor
#print axioms Dobrowolski.det_confluentMatrix
#print axioms Dobrowolski.prime_pow_dvd_charpoly_resultant
#print axioms Dobrowolski.traceLift_discr_floor
#print axioms Dobrowolski.traceLift_eval
#print axioms Dobrowolski.traceLift_discr_norm
#print axioms Dobrowolski.eliminate_off_circle_fraction
#print axioms Dobrowolski.Auxiliary.real_aux_log_bound
#print axioms Dobrowolski.Auxiliary.complex_aux_log_bound
#print axioms Dobrowolski.blichfeldt_weight_sum
#print axioms Dobrowolski.factorialCombination_sandwich
LEAN
```

Exit 0.

```text
'Dobrowolski.one_lt_measure_of_nontorsion_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.profile_lt_one_twentieth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.majorant_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.bounds_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.bounds_of_large_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.bounds_of_nonreciprocal_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.bounds_of_odd_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.all_degrees_iff_reciprocal_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.algebraic_bounds_of_odd_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.primitiveMinPoly_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.algebraic_bounds_of_reciprocal_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.exponents_eq_of_periodic_conjugates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.torsion_of_equal_class_products' depends on axioms: [propext, Quot.sound]
'Dobrowolski.class_mahler_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.det_confluentMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.prime_pow_dvd_charpoly_resultant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.traceLift_discr_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.traceLift_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.traceLift_discr_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.eliminate_off_circle_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.Auxiliary.real_aux_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.Auxiliary.complex_aux_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.blichfeldt_weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Dobrowolski.factorialCombination_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent arithmetic for the shortened tail

```sh
python3 -B check_tail.py
```

Exit 0.

```text
First passing integer x in [80,1000] for this profile and grid: 466
Uniform tail coefficient, rounded down: 0.6622035444
Previous integer's first-cell coefficient, rounded up: 0.6618875795
```

</details>
