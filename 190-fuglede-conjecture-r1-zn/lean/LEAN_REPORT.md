# Track 190 · Cyclic Fuglede theorems

Lean checked Theorems A, B and C for every parameter in the requested ranges, including the three explicit common complements, divisibility in A and both parts of the projection statement in B. The reverse implication in C does not assume either numerical bound on the primes. No requested lemma remains unfinished.

The proofs use finite sets of elements of `ZMod N` and the complex exponential. They do not depend on the experimental results in the earlier reports. The conclusions concern these finite cyclic groups only.

## Verification

- Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`.
- Mathlib tag `v4.34.0`, commit `5ed2965256430c3649e86755f9576b54eca72435`. The update hook unpacked 8,716 cached files with 192 already present. The explicit cache command confirmed all 8,908 files were decompressed. The project used cached Mathlib objects throughout.
- A fresh project build via `lake build` exited 0 in 6 minutes 54 seconds (414 seconds) with zero warnings. The prebuilt dependencies remained in place. The standalone verification and the declaration audit each exited 0.
- All nine public results and four character and Gram checks use exactly `propext`, `Classical.choice` and `Quot.sound`. All 315 named declarations across 61 proof modules use only subsets of this list. The [source check](evidence/source-check.txt) found zero prohibited constructs. [SHA-256 hashes](evidence/sources.sha256) identify the source files and configuration.
- The [kernel replay](evidence/kernel-replay.log) exited 0 for the five modules containing the nine main declarations. Lean’s `leanchecker` replayed their declarations using each module’s imported environment.

To reproduce in this directory, use the pinned toolchain and locked dependency revisions in the Lake manifest.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean evidence/AuditAll.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v FugledeCyclic.TheoremsAB FugledeCyclic.Projection FugledeCyclic.Size FugledeCyclic.ForwardC FugledeCyclic.TheoremC
shasum -a 256 -c evidence/sources.sha256
```

The [build log](evidence/build.log), [timing record](evidence/build-time.txt), [standalone signature and axiom checks](evidence/verify.log) and [full declaration audit](evidence/all-axioms.log) record the run. [Verify.lean](Verify.lean) also checks an expanded version of B's projection statement using the canonical `ZMod.castHom` on both sets.

## What was formalized

[Defs.lean](FugledeCyclic/Defs.lean) defines the terms directly. For a character indexed by `y`, the entry at `x` is the exponential of `2πi (x*y).val / N`. The spectral pair predicate requires nonemptiness, equal sizes and column orthogonality. [Pairing.lean](FugledeCyclic/Pairing.lean) identifies the pairing with `ZMod.stdAddChar`, proves character orthogonality and derives the reverse spectral pair using the equivalence of the two scaled Gram identities. Tiling means that each element has exactly one ordered pair of summands.

For level `j` in `1..n`, the pure zero test uses the frequency `N / p^j`. The proof identifies its exact order and proves that vanishing depends only on order. The set `digitSet p n J` uses representatives below `p^n`. The digit at position `n-j` must be zero for each `j ∈ J`, and every other digit is free. This is the base-p representation in equation (1). In A and C the extra divisibility test fixes the coordinate modulo `gcd B.card m` to zero, leaving the complementary cofactor unrestricted. B uses the given `s`. In C the second digit condition uses the original spectrum's pure q levels, as in equation (14).

The `NeZero` instances make the positive cyclic moduli available to Lean. Positivity follows from the numerical hypotheses in the requested statements. In particular a square-free natural number cannot be zero. Some intermediate propositions apply for a larger range than needed, so unused hypotheses in public statements may have names beginning with an underscore.

## Where to find the statements

- [A and B](FugledeCyclic/TheoremsAB.lean) include both equivalences and their common complements. [Size](FugledeCyclic/Size.lean) contains `theoremA_size_dvd`.
- [Projection](FugledeCyclic/Projection.lean) contains `theoremB_projection`.
- [C](FugledeCyclic/ForwardC.lean) includes the equivalence and the common complement. The independent [reverse theorem](FugledeCyclic/TheoremC.lean) has no prime-size inequality.

## Proof map

| Part | Key files and checked arguments |
|---|---|
| Characters and zeros | [Cyclotomic](FugledeCyclic/Cyclotomic.lean), [Digits](FugledeCyclic/Digits.lean), [Orders](FugledeCyclic/Orders.lean), [Partition](FugledeCyclic/Partition.lean) prove the integral mask criterion, the divisibility bound for pure zeros, the digit counts and the pure-level partition of a tiling. |
| Removing unused odd prime powers | [Weighted](FugledeCyclic/Weighted.lean), [Cuts](FugledeCyclic/Cuts.lean), [NestedGram](FugledeCyclic/NestedGram.lean), [Descent](FugledeCyclic/Descent.lean), [OddProjection](FugledeCyclic/OddProjection.lean) and [Odd](FugledeCyclic/Odd.lean) derive the weighted child test by finite Fourier averaging, prove the nested Gram identities, and use divisibility in the integral character ring to force off-block entries to vanish. |
| Matched digits | [Balance](FugledeCyclic/Balance.lean), [CutRank](FugledeCyclic/CutRank.lean), [Reflection](FugledeCyclic/Reflection.lean), [FourierBound](FugledeCyclic/FourierBound.lean), [LocalMatrix](FugledeCyclic/LocalMatrix.lean) and [Matched](FugledeCyclic/Matched.lean) prove prefix divisibility, the cut trace identity, the two repetition bounds and equality of the child Gram matrices. |
| Selection and transfer | [PieceRatio](FugledeCyclic/PieceRatio.lean), [LayerSteps](FugledeCyclic/LayerSteps.lean), [Erasure](FugledeCyclic/Erasure.lean) and [Transfer](FugledeCyclic/Transfer.lean) prove spectrality after independent choices of children and preserve a prescribed pair of possible colliding rows. The spectrum choices are fixed independently of those rows. |
| A and B | [Size](FugledeCyclic/Size.lean), [Complement](FugledeCyclic/Complement.lean), [Parity](FugledeCyclic/Parity.lean) and [TheoremsAB](FugledeCyclic/TheoremsAB.lean) prove the size formula, distinctness of sums, the common complements and the two equivalences. |
| B projection | [Binary](FugledeCyclic/Binary.lean), [UnsignedBase](FugledeCyclic/UnsignedBase.lean), [Uniform](FugledeCyclic/Uniform.lean), [ProjectionInduction](FugledeCyclic/ProjectionInduction.lean) and [Projection](FugledeCyclic/Projection.lean) handle the residual power of two, then convert the vanishing sums into orthogonality on the quotient. |
| Tiles give spectra | [Dilation](FugledeCyclic/Dilation.lean), [TileToSpec](FugledeCyclic/TileToSpec.lean), [TwoPrimeStructure](FugledeCyclic/TwoPrimeStructure.lean), [MixedZeros](FugledeCyclic/MixedZeros.lean), [CoreSpectrum](FugledeCyclic/CoreSpectrum.lean), [LiftSpectrum](FugledeCyclic/LiftSpectrum.lean) and [TheoremC](FugledeCyclic/TheoremC.lean) use Frobenius in the finite group algebra, induction on the two-prime order and lifting through the cofactor. |
| C forward | [ProductComplement](FugledeCyclic/ProductComplement.lean), [ShapeBase](FugledeCyclic/ShapeBase.lean), [OtherLevels](FugledeCyclic/OtherLevels.lean), [ShapeSmall](FugledeCyclic/ShapeSmall.lean) and [ForwardC](FugledeCyclic/ForwardC.lean) prove that the q levels persist across all selections and establish the exact product complement. |

### Choices in the proof

The formal proof works at the largest remaining column level. This needs the corresponding cut bounds from the reflection argument. The local matrix proof uses a trace identity for the difference of two diagonal blocks and positivity of a third block. It does not need simultaneous diagonalization.

The formal erasure keeps the selected labels in the original cyclic group. The selected submatrix itself has the required orthogonality, and the zero-level list loses the selected largest level. This permits induction on the size exponent with the ambient modulus fixed. In the parity base case, finite Fourier inversion and divisibility in the integral character ring prove the binary-mask assertion. These choices leave the public definitions and conclusions unchanged.

## Exact checked signatures

```text
FugledeCyclic.theoremA {p n m : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) (hm : Squarefree m) (hcop : p.Coprime m)
  [NeZero (p ^ n * m)] (A : Finset (ZMod (p ^ n * m))) (_ha : A.Nonempty) :
  IsSpectral (p ^ n * m) A ↔ Tiles (p ^ n * m) A
FugledeCyclic.theoremA_size_dvd {p n m : ℕ} (hp : Nat.Prime p) (_hn : 1 ≤ n) (hm : Squarefree m) (hcop : p.Coprime m)
  [NeZero (p ^ n * m)] (A : Finset (ZMod (p ^ n * m))) (h : IsSpectral (p ^ n * m) A) : A.card ∣ p ^ n * m
FugledeCyclic.theoremA_common_complement {p n m : ℕ} (hp : Nat.Prime p) (_hn : 1 ≤ n) (hm : Squarefree m)
  (hcop : p.Coprime m) [NeZero (p ^ n * m)] (B A : Finset (ZMod (p ^ n * m))) (h : IsSpectralPair (p ^ n * m) A B) :
  TilesWith (p ^ n * m) A (commonComplementA p n m B)
FugledeCyclic.theoremB {p n v s t : ℕ} (hp : Nat.Prime p) (hv : v ≤ n) (_hs : 1 ≤ s) (_ht : 1 ≤ t) (hst : s.Coprime t)
  (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p) [NeZero (p ^ n * s * t)] (A : Finset (ZMod (p ^ n * s * t)))
  (_ha : A.Nonempty) (hk : A.card = p ^ v * s) : IsSpectral (p ^ n * s * t) A ↔ Tiles (p ^ n * s * t) A
FugledeCyclic.theoremB_common_complement {p n v s t : ℕ} (hp : Nat.Prime p) (hm : p.Coprime (s * t)) (hst : s.Coprime t)
  (hlt : 2 ^ padicValNat 2 t < p) [NeZero (p ^ n * s * t)] {A B : Finset (ZMod (p ^ n * s * t))}
  (hk : A.card = p ^ v * s) (h : IsSpectralPair (p ^ n * s * t) A B) :
  TilesWith (p ^ n * s * t) A (commonComplementB p n s t B)
FugledeCyclic.theoremB_projection {s p n v t : ℕ} (hp : Nat.Prime p) (_hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
  (hst : s.Coprime t) (hm : p.Coprime (s * t)) (hlt : 2 ^ padicValNat 2 t < p) [NeZero (p ^ n * s * t)]
  [NeZero (p ^ n * s)] {A B : Finset (ZMod (p ^ n * s * t))} (hk : A.card = p ^ v * s)
  (h : IsSpectralPair (p ^ n * s * t) A B) : Projects (p ^ n * s) A B
FugledeCyclic.theoremC {p n q a m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hpodd : Odd p) (hn : 1 ≤ n)
  (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m) (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p)
  (htwo : q = 2 → 2 ^ a < p) [NeZero (p ^ n * q ^ a * m)] (A : Finset (ZMod (p ^ n * q ^ a * m))) (_ha : A.Nonempty) :
  IsSpectral (p ^ n * q ^ a * m) A ↔ Tiles (p ^ n * q ^ a * m) A
FugledeCyclic.theoremC_tile_to_spectral {m p q n a : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
  (hm : Squarefree m) (hcop : (p * q).Coprime m) [NeZero (p ^ n * q ^ a * m)] {A : Finset (ZMod (p ^ n * q ^ a * m))}
  (h : Tiles (p ^ n * q ^ a * m) A) : IsSpectral (p ^ n * q ^ a * m) A
FugledeCyclic.theoremC_common_complement {p n q a m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
  (hpodd : Odd p) (_hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p * q).Coprime m)
  (hodd : q ≠ 2 → Nat.gcd 2 m * q ^ (a - 1) < p) (htwo : q = 2 → 2 ^ a < p) [NeZero (p ^ n * q ^ a * m)]
  (B A : Finset (ZMod (p ^ n * q ^ a * m))) (h : IsSpectralPair (p ^ n * q ^ a * m) A B) :
  TilesWith (p ^ n * q ^ a * m) A (commonComplementC p n q a m B)
```

### Character and matrix checks

```text
FugledeCyclic.charPair_std {N : ℕ} [NeZero N] (x y : ZMod N) : charPair N x y = ZMod.stdAddChar (x * y)
FugledeCyclic.charPair_sum {N : ℕ} [NeZero N] (y : ZMod N) (hy : y ≠ 0) : ∑ x, charPair N x y = 0
FugledeCyclic.gram_comm.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (H : Matrix ι κ ℂ) (hc : Fintype.card ι = Fintype.card κ) {k : ℂ} (hk : k ≠ 0) :
  H.conjTranspose * H = k • 1 ↔ H * H.conjTranspose = k • 1
FugledeCyclic.isSpectralPair_comm {N : ℕ} [NeZero N] {A B : Finset (ZMod N)} :
  IsSpectralPair N A B ↔ IsSpectralPair N B A
```

The predicate `Projects M A B` in [Reduction.lean](FugledeCyclic/Reduction.lean) is the conjunction of injectivity on A, injectivity on B and `IsSpectralPair M (A.image (red M)) (B.image (red M))`. The reduction `red M x` is the residue of `x.val` modulo M. The lemma `red_eq` identifies this with the quotient homomorphism when M divides the original modulus.

## Axioms printed by Lean

```text
'FugledeCyclic.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremA_size_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremA_common_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremB_common_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremB_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremC_tile_to_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.theoremC_common_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.charPair_std' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.charPair_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.gram_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'FugledeCyclic.isSpectralPair_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
```
