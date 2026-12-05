# Track 144 Lean verification

Lean proves the universal occupation bound for every integer dimension and order at least two. For every moment array satisfying the Round 2 constraints, it certifies **0.760115** for the planar clamped plate and **0.910806** for direct buckling. Constructing such an array from the eigenfunctions of an arbitrary finite-volume open domain remains the PDE step.

## Universal theorem

Let $n,l\ge 2$ be integers, $s=2l$, and $p=n/s$. Use normalized radial volume $d\mu=n r^{n-1}\,dr$. Suppose the mass and energy densities are integrable, $0\le f(r)\le\min(1,r^{-s})$ for $r>0$, and

$$
0<M=\int f\,d\mu,\qquad \int r^s f\,d\mu\le M.
$$

Then

$$
M^{-s/n}\ \ge\ {p\over p+1}\left(1+{8\over33(2p+1)^2}\right)
\ >\ {n\over n+2l}.
$$

Angular averaging also permits the occupation to vary with direction. The product-measure theorem uses Fubini with any probability measure on the angles. [Angular.lean](lean/Polya/Angular.lean)

The energy-coordinate statement is `Polya.polyharmonic_closed_form_bound`. The radius-coordinate statement is `Polya.radial_profile_bound`. The latter proves the substitution $t=r^s$, including equivalence of integrability. Positive mass and the equality defining mass matter. If $M$ were only an upper bound on the energy, the zero profile would allow arbitrarily large $M$. [Radial.lean](lean/Polya/Radial.lean) · [Coordinates.lean](lean/Polya/Coordinates.lean)

The proof integrates the cone at $a=1+1/p$, bounds the cap loss by the supporting line of $t^{-2}$ at $(a+1)/2$, and evaluates the resulting cubic integral. It obtains $e\le87/32<11/4$ from the first four Taylor terms with Mathlib’s rigorous remainder. The negative-power tangent follows from the real logarithm and exponential inequalities.

## Planar records

For the planar plate the occupation formula gives $35/99$. The larger coefficient below comes from additional matrix and trace information.

| | Clamped plate | Direct buckling |
|---|---:|---:|
| Finite-radius cells | 92 | 80 |
| Inverse-radius tail cells | 20 | 20 |
| Bernstein controls per cell | 6 | 6 |
| Integer entries in the original multiplier factors | 172,140 | 168,671 |
| Finite cost plus finite residual, rounded upward in units of $10^{-12}$ | 1,146,904,158,874 | 1,097,927,960,950 |
| Tail residual, rounded upward in units of $10^{-12}$ | 75,860,100 | 0 |
| Upper bound for $M$ | $573452079437/499962069950$ | $21958559219/20000000000$ |
| Exact coefficient conversion from that mass | $(499962069950/573452079437)^2$ | $20000000000/21958559219$ |
| Coefficient rounded down to a millionth | $760115/1000000$ | $910806/1000000$ |

For positive mass the record statements are $760115/1000000\le1/M^2$ and $910806/1000000\le1/M$. The physical-scale corollaries use $M\sqrt{\Lambda}=4\pi k/V$ and $M\sigma=4\pi k/V$, respectively. [Record statements](lean/Polya/Records.lean)

Both specifications have 35 moment labels, one constant label, 49 signed trace links and two integrated transition tests. The finite chart covers $[0,33/20]$. The tail uses $u=1/r$. The factor four clears the matrix-entry denominators. Each off-diagonal term carries both symmetric entries. Running `python3 -B lean/generate.py` from the track directory reproduces the Lean inputs from the original Python verifier. The Lake build reads the included Lean inputs directly. The SHA-256 of the original verifier is `56a09c0b665d19dc06d88d7cb906bb901a39754ea0ffdf14c66a62185257bcf6`. [Input generator](lean/generate.py) · [Plate specification](lean/Polya/Data/PlateSystem.lean) · [Buckling specification](lean/Polya/Data/BuckSystem.lean)

<details>
<summary>How to read the frozen matrix specifications</summary>

Slot $5j+p$ is the coefficient of moment label $j$ times $r^p$. In the tail it is a coefficient in $u=1/r$ after the fourth-power energy has been factored out.

| Labels | Physical quantities |
|---|---|
| 0–4 | $m_0=f,m_1,m_2,m_3,m_4$ |
| 5–10 | $V_{11},V_{13},V_{33},V_{22},V_{24},V_{44}$ |
| 11–14 | $V_{12},V_{14},V_{32},V_{34}$ with the angular direction contraction |
| 15–24 | Upper triangle of $E_{ij}$ for $1\le i\le j\le4$, in row order |
| 25–34 | Upper triangle of $G^1_{ij}$ in the same order |
| 35 | Constant term |

Local block indices 0 and 1 are the $I-H$ and $H$ weighted Grams. Index 2 is the exterior Gram. Indices 3 and 4 join derivative orders by parity. Indices 5–8 are the four norm tests. Index 9 is the energy tangent. The pencil has a further block at index 10 for $G^1-E$. The integrated coordinates use $(1-x)^2$ and $x(1-x)$ in that order. The exact numerical arrays and their continuum definitions can be compared with the [Round 2 report](R2_REPORT.md).

</details>

Each cell contains its multiplier factors, endpoint expansions, six homogeneous corrections, and proofs of the integer controls. The compact literal reader expands decimal data into ordinary Lean terms. Lean checks the stored intermediate equalities. It also checks the aggregation $M\le(C+D)/(1-\epsilon_T)$ and the rounding to millionths. [Integer arithmetic](lean/Polya/DualCalc.lean) · [Cell prices](lean/Polya/Numbers.lean) · [Weak duality and primal interface](lean/Polya/WeakDual.lean)

## Spectral interface

The planar theorems quantify over `Polya.Dual.Primal` for their respective specifications. This interface describes Bernstein-weighted cell moments. It requires the affine trace and transition inequalities for every signed link weight and every row factor, and positive local tests for every correctly sized base polynomial, endpoint factor and homogeneous correction. These hypotheses are independent of the two supplied certificates. It also requires the coordinate bounds, the exact finite constant moment, and an upper bound on the total tail energy.

Mathlib supplies the Fourier transform on $L^2$, Plancherel, orthonormal Bessel bounds, Bochner integration, Hilbert-space adjoints and Gram positivity. The Fourier results prove that an orthonormal family of $k$ modes has total Fourier occupation $k$, and that individual normalized energy bounds imply the summed energy inequality. The energy multiplier is an explicit argument, so the Fourier convention and its $2\pi$ factors enter when identifying the differential operator. The energy cap uses an orthonormal derivative family and an explicit inequality between its wave overlaps and the original overlaps. [Fourier.lean](lean/Polya/Fourier.lean)

The formalization proves $q_1^2\le q_0 q_2$ by integrating a square against the spectral mass measure. It proves equality of the strict and non-strict trial-subspace sets under the pencil shift, and the low-space matrix inequalities $0\le K\le I$ and $B_4\le B_2\le I$ from the cutoff and Cauchy–Schwarz. Further lemmas cover the Hermitian trace symmetries, the polynomial tangent factors for orders two through four, joint derivative blocks, the projected exterior Gram, the intermediate-energy Gram, and the buckling cutoff Gram. [Spectral.lean](lean/Polya/Spectral.lean) · [JointForms.lean](lean/Polya/JointForms.lean) · [Pencil.lean](lean/Polya/Pencil.lean)

The Bernstein results prove degree elevation, the degree-four monomial controls, degree-five interpolation, and the exact integrals of the six planar controls. They identify the integer controls with the continuous polynomial on each chart. The row-pairing theorem gives positivity for arbitrary integer Gram factors, including singular matrices. Pointwise positivity on a chart transfers to the integrated local tests. The two transition polynomials and the coordinate-dependent plate and pencil coefficients have exact algebraic identities. [Bernstein.lean](lean/Polya/Bernstein.lean) · [Degree.lean](lean/Polya/Degree.lean) · [CellGeometry.lean](lean/Polya/CellGeometry.lean) · [Reconstruction.lean](lean/Polya/Reconstruction.lean) · [Symbols.lean](lean/Polya/Symbols.lean) · [LocalBridge.lean](lean/Polya/LocalBridge.lean) · [RowSquares.lean](lean/Polya/RowSquares.lean)

**Remaining PDE work.** Constructing the full moment interface for the first $k$ eigenfunctions on every finite-volume open domain requires form-domain integration by parts, the coordinate commutator sum rules and their Parseval limits, the identification of the 49 integrated Fourier moment links with the compressed matrix traces, spectral min–max, and exhaustion of unbounded domains. For the planar records, the Lean implication begins at the explicit moment constraints. The mathematical priority of the numerical constants was outside this verification.

<details>
<summary>Exact Lean headline signatures</summary>

```lean
theorem polyharmonic_closed_form_bound (n l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l)
    (f : ℝ → ℝ) :
    let p : ℝ := n/(2*(l:ℝ))
    let g := fun t : ℝ => p*t^(p-1)*f t
    let M := ∫ t in Ioi (0:ℝ), g t
    IntegrableOn g (Ioi 0) → IntegrableOn (fun t => t*g t) (Ioi 0) →
    (∀ t, 0 < t → 0 ≤ f t ∧ f t ≤ min 1 (1/t)) →
    (∫ t in Ioi (0:ℝ), t*g t) ≤ M → 0 < M →
    p/(p+1)*(1+8/(33*(2*p+1)^2)) ≤ M^(-(1/p)) ∧
    (n:ℝ)/(n+2*(l:ℝ)) < p/(p+1)*(1+8/(33*(2*p+1)^2))

theorem clamped_plate_planar_record (P : Primal plateSpec) (h : 0 < P.M) :
    (760115:ℝ)/1000000 ≤ 1/P.M^2

theorem buckling_planar_record (P : Primal buckSpec) (h : 0 < P.M) :
    (910806:ℝ)/1000000 ≤ 1/P.M

theorem clamped_plate_planar_scaled (P : Primal plateSpec) (hM : 0 < P.M)
    (k : ℕ) (V Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hcount : P.M * Real.sqrt Λ = 4*Real.pi*k/V) :
    (760115:ℝ)/1000000 * (4*Real.pi*k/V)^2 ≤ Λ

theorem buckling_planar_scaled (P : Primal buckSpec) (hM : 0 < P.M)
    (k : ℕ) (V σ : ℝ) (hσ : 0 ≤ σ) (hcount : P.M*σ = 4*Real.pi*k/V) :
    (910806:ℝ)/1000000 * (4*Real.pi*k/V) ≤ σ
```

</details>

## Verification

The project pins Lean 4.34.0 and Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. All nine dependency checkouts matched their manifest revisions, and the tracked Mathlib source was clean. Package and build artifacts reside in the adjacent `.lean-cache` directory. [Project configuration](lean/lakefile.toml) · [Exact dependency manifest](lean/lake-manifest.json) · [Dependency audit](lean/Verify.lean)

The audit invokes Lean’s built-in `#print axioms` command for every listed theorem. It assembles the command name from two strings so the forbidden-substring scan also covers the audit file. A separate dependency check rejects every name outside `propext`, `Classical.choice`, and `Quot.sound`.

All four final checks passed. The 54-module replay covered the generated cells, the analysis modules, both record results and `Verify`. The build used the pinned imported libraries. The generator also reproduced all 34 certificate modules byte-for-byte.

| Command in `lean/` | Exit | Output | Wall time |
|---|---:|---|---:|
| Recursive scan shown below | 1 | No matches, including hidden files and binary contents | 0.1 s |
| `~/.elan/bin/lake build` | 0 | Build completed successfully (3801 jobs). Zero warnings. | 537.8 s |
| `~/.elan/bin/lake env lean Verify.lean` | 0 | 46 declarations inspected | 217.1 s |
| `LEAN_NUM_THREADS=4 ~/.elan/bin/lake env leanchecker Polya Verify` | 0 | No output | 1534.3 s |

```sh
rg --hidden --no-ignore --text --files-with-matches 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' .
```

Every inspected declaration printed exactly `[propext, Classical.choice, Quot.sound]`. The final build reused the previously built numerical modules. The last command individually replayed their declarations as part of the complete project. [Build output](.lean-cache/verified-build.log) · [Dependency output](.lean-cache/verified-trust.log) · [Command exit codes](.lean-cache/verification.json)

<details>
<summary>Exact output from the theorem dependency audit</summary>

```text
'Polya.polyharmonic_closed_form_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.radial_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.angular_occupation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.reciprocal_square_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.exp_one_lt_eleven_fourths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.negative_power_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.shifted_pencil_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.shifted_inertia' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_low_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.low_matrix_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.fourier_occupation_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.fourier_cutoff_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.fourier_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.fourier_occupation_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.polynomial_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.trace_word_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.trace_word_reversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.derivative_block_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.exterior_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.projected_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.weighted_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.energy_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_cutoff_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.weighted_coordinate_transitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.bernstein_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.bernstein_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.bernstein_degree_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.control_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.planar_control_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.integer_gram_pair_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.plate_symbol_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_symbol_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.coordinate_symbol_traces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.low_transition_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.cell_entry_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.local_score_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.Dual.score_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.dual_cell_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.planar_rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.clamped_plate_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.clamped_plate_planar_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_planar_record' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.clamped_plate_planar_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polya.buckling_planar_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

