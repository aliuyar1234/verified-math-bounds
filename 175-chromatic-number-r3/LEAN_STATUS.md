# Track 175 Lean verification

**Theorem A is proved without hypotheses.** The measurable independence density in three dimensions is at most 12.41%. Eight measurable colors cannot cover the space while avoiding unit distances within each color. Lean 4.35.0 independently replayed all 426 project modules. Theorem B (ten colors) remains a written geometric and topological proof with exact Python checks of finite cases. An independent adversarial AI audit rated it SOUND. Independent human peer review is pending.

## Public statements

The namespace is `Track175`. [Density.lean](lean/Track175/Density.lean) uses Euclidean three-space, completed Lebesgue measurability, pointwise unit-distance avoidance, and the limsup over real side lengths of the supremum over all translated cubes. The palette infimum is in the extended natural numbers.

~~~lean
theorem density_bound : m₁ ≤ 1241 / 10000
theorem coloring_bound : 9 ≤ χₘ
theorem theoremA : m₁ ≤ 1241 / 10000 ∧ 9 ≤ χₘ

theorem Record.theoremA :
    m₁ ≤ 1241 / 10000 ∧ (1241 : ℝ) / 10000 < 1 / 8 ∧ 9 ≤ χₘ
theorem Record.witness_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Record.witness t
theorem Record.cost : CostBound (10^12) (1241 / 10000) (1234 / 10000) Record.witness
~~~

[TheoremA.lean](lean/Track175/TheoremA.lean) supplies both inputs of the [spectral reduction](lean/Track175/Record.lean). The density, coloring and combined conclusions depend on exactly `[propext, Classical.choice, Quot.sound]`.

## Real interval proof

1. [Spectrum](lean/Track175/Interval/Spectrum.lean) bounds the frequencies and amplitudes in the witness. [Window](lean/Track175/Interval/Window.lean) proves that interpolation using 96 half-unit samples differs from the witness by at most 75,000 in the stored integer units on each central half-unit cell.
2. [Node](lean/Track175/Interval/Node.lean) bounds the error at each sample by 310,000 units. The [107 sample files](lean/Track175/Interval/BookAll.lean) cover 27,247 positive half-integer grid points. [Coverage](lean/Track175/Interval/Coverage.lean) adds the exact origin and the 47 reflected points needed by the first windows. The integer proposals are checked in Lean, including the trigonometric recurrence, [Bessel error propagation](lean/Track175/Interval/Stability.lean), derivative, scalar terms, and packed quadratic forms.
3. [Homogeneous](lean/Track175/Interval/Homogeneous.lean) and [Reconstruct](lean/Track175/Interval/Reconstruct.lean) identify the two Bernstein tables with the interpolating polynomial. [RowBound](lean/Track175/Interval/RowBound.lean) includes the rounding and sample errors. [Both certificates](lean/Track175/Interval/Tables.lean) cover all 27,200 half-unit cells, split into 54,400 quarter-unit intervals. Each polynomial lower bound covers the full interpolation error.
4. [Middle](lean/Track175/Interval/Middle.lean) covers every real frequency from zero up to 13,600. [OuterData](lean/Track175/OuterData.lean) covers every frequency at or above 13,600.

The [sample generator](lean/scripts/values.py) reproduced all 27,247 stored proposals on this machine. The [sample](lean/scripts/samples.py), [matrix](lean/scripts/frequency.py), [sample assembly](lean/scripts/book.py) and [Bernstein](lean/scripts/bernstein.py) generators produce Lean source. The build and kernel replay use the stored source directly.

## Spectral cost proof

- [Residual positivity](lean/Track175/Residual/All.lean) proves `Words.residual_psd (l : ℕ) (x : Elimination.Vector) : 0 ≤ Words.residual l x`. This is a real quadratic form incorporating every signed link and exact Legendre value. Its normalization is twice the integer scale `S = 2^104`. The proof covers all 16,385 requested degrees and both continuations. It uses direct elimination for degrees 0 through 1199. From 1200 onward, two parity matrices and weighted diagonal bounds cover all remaining degrees. The [packed arithmetic](lean/Track175/Residual/Test.lean) checks recurrence and rounding errors through degree 16384. [Energy monotonicity](lean/Track175/Residual/AngularTail.lean) handles arbitrarily large degrees. The proof uses all 4,858 signed links. The grouped checks replace thousands of repeated elimination steps.
- [Occupied and vacant kernels](lean/Track175/ShellKernel.lean) use an actual joint probability law for the periodic point and a random orthogonal transformation. [Triangle accounting](lean/Track175/OccupiedCuts.lean) covers the 1,108 upper constraints and all 384 four-point cuts.
- [Uniform latitude](lean/Track175/Latitude.lean), [Funk–Hecke](lean/Track175/FunkHecke.lean) and the [plane-wave product formula](lean/Track175/PlaneDegree.lean) give the full [spectral shell energies](lean/Track175/FullEnergy.lean) and their [infinite parity sums](lean/Track175/FullSums.lean). [The occupied series](lean/Track175/OccupiedSeries.lean) is proved at every angle by bounding the omitted squared error by the full Parseval remainder. [LinkSums](lean/Track175/LinkSums.lean) applies the result to all signed three-point terms, including collinear entries.
- [Scalar accounting](lean/Track175/ScalarCost.lean) uses the actual signed cuts, line inequalities, and the vanishing unit moment. [ShellData](lean/Track175/ShellData.lean) reconstructs all 135 remaining blocks from the multipliers. [TraceGram](lean/Track175/TraceGram.lean) transfers the certified forms to bounded real fields.
- [Derivative limits](lean/Track175/SlopeLimits.lean) and [background augmentation](lean/Track175/Background.lean) complete the degree-wise inequalities. [ShellTrace](lean/Track175/ShellTrace.lean) sums the degree and parity terms. [Cost](lean/Track175/Cost.lean) proves the spectral cost bound unconditionally for the record witness.

## Checked components

- [Periodization](lean/Track175/Torus.lean) and [inner regularity](lean/Track175/Compact.lean) give the full transfer from a compact set with a gap on a probability torus. [Coloring](lean/Track175/Coloring.lean) includes covers with overlaps and null exceptions.
- [Fourier normalization](lean/Track175/Fourier.lean), [spherical averaging](lean/Track175/Ball.lean), [vanishing sinc and cosine moments](lean/Track175/Moments.lean), and [line inequalities](lean/Track175/Line.lean) lead to the separate [4/25 proof](lean/Track175/LineBound.lean) with steps 1/8 and 1/4.
- Lean proves [Legendre rounding control](lean/Track175/LegendreInt.lean), the [Bessel integral identity](lean/Track175/Projection.lean), [parity sums](lean/Track175/Parity.lean), and [spectral mean-square differentiability](lean/Track175/Derivative.lean).
- [Fraction-free elimination](lean/Track175/PSD.lean) proves [positive semidefiniteness](lean/Track175/Gram/All.lean) for 139 stored matrices. These comprise the covariance matrix, 135 derivative-augmented shell matrices, the additional background augmentation at degree zero, and two parity matrices. A separate data check reconstructed all 55,524 entries against the original JSON. The separate residual proof is described above.
- [Integer accounting](lean/Track175/Accounting.lean) and [tail estimates](lean/Track175/Tail.lean) cover 28,433 signed terms in 137 blocks. The tail uses a discrete Bessel energy identity. All blocks together charge 1,846,009,902 in stored units.

The source is Ali Uyar’s Track 175 `record.json`, SHA-256 `7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb`. The [scalar](lean/scripts/assemble.py) and [matrix](lean/scripts/grams.py) generators run outside Lean. The [separate comparison](lean/scripts/compare.py) ran the source directory’s independent reader and matched all 28,433 signed coefficients. The kernel checks the transcribed lists. The Python comparison supplies provenance only.

## Verification

Run the following inside `lean/` with Lean 4.35.0 and Mathlib v4.35.0. The dependency audit in [Verify.lean](lean/Verify.lean) rejects any dependency outside `[propext, Classical.choice, Quot.sound]`. Some integer checks use a strict subset. The source scan returns exit code 1 when there are no matches. The independent replay checks the private declarations in the certificate files too.

~~~sh
shasum -a 256 -c sources.sha256
export LEAN_NUM_THREADS=3
lake exe cache get
rg -n -a --hidden --no-ignore '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial|ofReduceBool|trustCompiler|skipKernelTC)\b' . --glob '!{.lake/**}'
lake build
lake env lean Verify.lean
lake env leanchecker -v Track175 Verify
~~~

### Final verification

The final run used `LEAN_NUM_THREADS=3`. The [source manifest](lean/sources.sha256) covers all 426 Lean files. Every module matched the replay log exactly and all source hashes were unchanged. The table reports the recorded run. This source distribution omits local build directories and logs.

| Check | Exit | Result |
|---|---:|---|
| Source scan | 1 | Zero matches |
| Lake build | 0 | 3,583 jobs, zero warnings, 50.06 s |
| Theorems and dependencies | 0 | 4,222 declarations audited, 12.41 s |
| Kernel replay | 0 | 426 modules, 3959.27 s |
