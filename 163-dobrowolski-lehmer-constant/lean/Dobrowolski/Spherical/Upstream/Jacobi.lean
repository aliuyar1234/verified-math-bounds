import Dobrowolski.Spherical.Upstream.Features

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section
open scoped BigOperators
def truncatedHarmonicDimension (n k L : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc k L, Gegenbauer.harmonicDimension n i

theorem truncatedHarmonicDimension_le_successor
    {n : ℕ} (hn : 2 ≤ n) (k L : ℕ) :
    truncatedHarmonicDimension n k L ≤
      Gegenbauer.harmonicDimension (n + 1) L := by
  calc
    truncatedHarmonicDimension n k L =
        ∑ i ∈ Finset.Icc k L,
          Gegenbauer.harmonicDimension n i := rfl
    _ ≤ ∑ i ∈ Finset.range (L + 1),
          Gegenbauer.harmonicDimension n i := by
      apply Finset.sum_le_sum_of_subset
      intro i hi
      have hi' := (Finset.mem_Icc.mp hi).2
      apply Finset.mem_range.mpr
      omega
    _ = Gegenbauer.harmonicDimension (n + 1) L :=
      Gegenbauer.harmonicDimension_branch_sum hn L
theorem harmonicDimension_le_truncated
    (n k L : ℕ) (hkl : k ≤ L) :
    Gegenbauer.harmonicDimension n k ≤
      truncatedHarmonicDimension n k L := by
  unfold truncatedHarmonicDimension
  apply Finset.single_le_sum
  · intro i hi
    exact Nat.zero_le _
  · exact Finset.mem_Icc.mpr ⟨le_rfl, hkl⟩

end
noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Jacobi

abbrev Index (k L : ℕ) := Fin (L - k + 1)

abbrev Space (k L : ℕ) := EuclideanSpace ℝ (Index k L)

def matrix (n k L : ℕ) : Matrix (Index k L) (Index k L) ℝ :=
  Gegenbauer.jacobiMatrix n k L

theorem matrix_hermitian (n k L : ℕ) : (matrix n k L).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h := congrArg
    (fun A : Matrix (Index k L) (Index k L) ℝ => A i j)
    (Gegenbauer.jacobiMatrix_symmetric n k L)
  simpa [matrix] using h

def operator (n k L : ℕ) : Space k L →ₗ[ℝ] Space k L :=
  Matrix.toEuclideanLin (matrix n k L)

theorem operator_isSymmetric (n k L : ℕ) :
    (operator n k L).IsSymmetric := by
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (matrix_hermitian n k L)

def continuousOperator (n k L : ℕ) : Space k L →L[ℝ] Space k L :=
  LinearMap.toContinuousLinearMap (operator n k L)

def rayleigh (n k L : ℕ) (x : Space k L) : ℝ :=
  (continuousOperator n k L).rayleighQuotient x

theorem rayleigh_bddAbove (n k L : ℕ) :
    BddAbove
      (Set.range
        (fun x : {x : Space k L // x ≠ 0} => rayleigh n k L x)) := by
  refine ⟨‖continuousOperator n k L‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans
    ((continuousOperator n k L).rayleighQuotient_le_norm x)

def topEigenvalue (n k L : ℕ) : ℝ :=
  ⨆ x : {x : Space k L // x ≠ 0}, rayleigh n k L x

theorem rayleigh_le_top (n k L : ℕ) (x : Space k L) (hx : x ≠ 0) :
    rayleigh n k L x ≤ topEigenvalue n k L := by
  exact le_ciSup (rayleigh_bddAbove n k L) ⟨x, hx⟩

theorem topEigenvalue_hasEigenvalue (n k L : ℕ) :
    Module.End.HasEigenvalue (operator n k L) (topEigenvalue n k L) := by
  have h := (operator_isSymmetric n k L).hasEigenvalue_iSup_of_finiteDimensional
  simpa [topEigenvalue, rayleigh, continuousOperator,
    ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply] using h

theorem exists_topEigenvector (n k L : ℕ) :
    ∃ x : Space k L, x ≠ 0 ∧
      operator n k L x = topEigenvalue n k L • x := by
  obtain ⟨x, hx⟩ :=
    (topEigenvalue_hasEigenvalue n k L).exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

theorem rayleigh_eq_inner (n k L : ℕ) (x : Space k L) :
    rayleigh n k L x =
      @inner ℝ (Space k L) _ (operator n k L x) x / ‖x‖ ^ 2 := by
  rfl

end Jacobi

end

noncomputable section

set_option autoImplicit false

open Metric
open scoped BigOperators InnerProductSpace

namespace Perron

def coordinateAbs (k L : ℕ) (x : Jacobi.Space k L) : Jacobi.Space k L :=
  WithLp.toLp 2 (fun p : Jacobi.Index k L => |x p|)

theorem coordinateAbs_nonneg (k L : ℕ)
    (x : Jacobi.Space k L) (p : Jacobi.Index k L) :
    0 ≤ coordinateAbs k L x p := by
  exact abs_nonneg _

theorem coordinateAbs_norm (k L : ℕ) (x : Jacobi.Space k L) :
    ‖coordinateAbs k L x‖ = ‖x‖ := by
  have hsquare : ‖coordinateAbs k L x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro p hp
    simp [coordinateAbs]
  nlinarith [norm_nonneg (coordinateAbs k L x), norm_nonneg x]

theorem coordinateAbs_ne_zero (k L : ℕ)
    {x : Jacobi.Space k L} (hx : x ≠ 0) :
    coordinateAbs k L x ≠ 0 := by
  intro habs
  have hnorm := coordinateAbs_norm k L x
  rw [habs, norm_zero] at hnorm
  exact hx (norm_eq_zero.mp hnorm.symm)

theorem matrix_entry_nonneg {n : ℕ} (hn : 3 ≤ n)
    (k L : ℕ) (p q : Jacobi.Index k L) :
    0 ≤ Jacobi.matrix n k L p q := by
  unfold Jacobi.matrix Gegenbauer.jacobiMatrix
  split_ifs with hpq hqp
  · exact (Gegenbauer.jacobiCoefficient_pos hn (by omega)).le
  · exact (Gegenbauer.jacobiCoefficient_pos hn (by omega)).le
  · exact le_rfl

theorem inner_le_inner_coordinateAbs {n : ℕ} (hn : 3 ≤ n)
    (k L : ℕ) (x : Jacobi.Space k L) :
    @inner ℝ (Jacobi.Space k L) _ (Jacobi.operator n k L x) x ≤
      @inner ℝ (Jacobi.Space k L) _
        (Jacobi.operator n k L (coordinateAbs k L x))
        (coordinateAbs k L x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ p : Jacobi.Index k L,
      (∑ q : Jacobi.Index k L,
        Jacobi.matrix n k L p q * x q) * x p) ≤
    (∑ p : Jacobi.Index k L,
      (∑ q : Jacobi.Index k L,
        Jacobi.matrix n k L p q * |x q|) * |x p|)
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro q hq
  have hentry := matrix_entry_nonneg hn k L p q
  have hproduct : x q * x p ≤ |x q| * |x p| := by
    calc
      x q * x p ≤ |x q * x p| := le_abs_self _
      _ = |x q| * |x p| := abs_mul _ _
  calc
    Jacobi.matrix n k L p q * x q * x p =
        Jacobi.matrix n k L p q * (x q * x p) := by ring
    _ ≤ Jacobi.matrix n k L p q * (|x q| * |x p|) :=
      mul_le_mul_of_nonneg_left hproduct hentry
    _ = Jacobi.matrix n k L p q * |x q| * |x p| := by ring

theorem rayleigh_le_coordinateAbs {n : ℕ} (hn : 3 ≤ n)
    (k L : ℕ) (x : Jacobi.Space k L) :
    Jacobi.rayleigh n k L x ≤
      Jacobi.rayleigh n k L (coordinateAbs k L x) := by
  rw [Jacobi.rayleigh_eq_inner, Jacobi.rayleigh_eq_inner,
    coordinateAbs_norm]
  gcongr
  exact inner_le_inner_coordinateAbs hn k L x

theorem rayleigh_eq_of_eigenvector
    (n k L : ℕ) (x : Jacobi.Space k L) (hx : x ≠ 0)
    (eigenvalue : ℝ)
    (heig : Jacobi.operator n k L x = eigenvalue • x) :
    Jacobi.rayleigh n k L x = eigenvalue := by
  rw [Jacobi.rayleigh_eq_inner, heig,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm : ‖x‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  field_simp [hnorm]

theorem coordinateAbs_top_rayleigh
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ)
    (x : Jacobi.Space k L) (hx : x ≠ 0)
    (heig : Jacobi.operator n k L x =
      Jacobi.topEigenvalue n k L • x) :
    Jacobi.rayleigh n k L (coordinateAbs k L x) =
      Jacobi.topEigenvalue n k L := by
  have hbelow := rayleigh_le_coordinateAbs hn k L x
  have habs := coordinateAbs_ne_zero k L hx
  have habove := Jacobi.rayleigh_le_top n k L
    (coordinateAbs k L x) habs
  have hxray := rayleigh_eq_of_eigenvector n k L x hx
    (Jacobi.topEigenvalue n k L) heig
  rw [hxray] at hbelow
  exact le_antisymm habove hbelow

theorem exists_nonnegative_topEigenvector
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ) :
    ∃ x : Jacobi.Space k L,
      x ≠ 0 ∧
      Jacobi.operator n k L x = Jacobi.topEigenvalue n k L • x ∧
      ∀ p : Jacobi.Index k L, 0 ≤ x p := by
  obtain ⟨x, hx, heig⟩ := Jacobi.exists_topEigenvector n k L
  let y : Jacobi.Space k L := coordinateAbs k L x
  have hy : y ≠ 0 := coordinateAbs_ne_zero k L hx
  have hyray : Jacobi.rayleigh n k L y =
      Jacobi.topEigenvalue n k L :=
    coordinateAbs_top_rayleigh hn k L x hx heig
  have hself : IsSelfAdjoint (Jacobi.continuousOperator n k L) := by
    exact (Jacobi.operator_isSymmetric n k L).isSelfAdjoint
  have hmax :
      IsMaxOn (Jacobi.continuousOperator n k L).reApplyInnerSelf
        (sphere (0 : Jacobi.Space k L) ‖y‖) y := by
    intro z hz
    have hnorm : ‖z‖ = ‖y‖ := by simpa using hz
    have hznonzero : z ≠ 0 := by
      intro hzzero
      rw [hzzero, norm_zero] at hnorm
      exact hy (norm_eq_zero.mp hnorm.symm)
    have hray := Jacobi.rayleigh_le_top n k L z hznonzero
    rw [← hyray] at hray
    change
      (Jacobi.continuousOperator n k L).reApplyInnerSelf z /
        ‖z‖ ^ 2 ≤
        (Jacobi.continuousOperator n k L).reApplyInnerSelf y /
          ‖y‖ ^ 2 at hray
    rw [hnorm] at hray
    have hnormpos : 0 < ‖y‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hy)
    exact (div_le_div_iff_of_pos_right hnormpos).mp hray
  have heigy := hself.hasEigenvector_of_isMaxOn hy hmax
  refine ⟨y, hy, ?_, fun p => coordinateAbs_nonneg k L x p⟩
  have happly := heigy.apply_eq_smul
  simpa [Jacobi.topEigenvalue, Jacobi.rayleigh,
    Jacobi.continuousOperator] using happly

theorem exists_nonnegative_unit_topEigenvector
    {n : ℕ} (hn : 3 ≤ n) (k L : ℕ) :
    ∃ x : Jacobi.Space k L,
      ‖x‖ = 1 ∧
      Jacobi.operator n k L x = Jacobi.topEigenvalue n k L • x ∧
      ∀ p : Jacobi.Index k L, 0 ≤ x p := by
  obtain ⟨x, hx, heig, hnonneg⟩ :=
    exists_nonnegative_topEigenvector hn k L
  have hnormpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnormpos)]
    exact inv_mul_cancel₀ (ne_of_gt hnormpos)
  · rw [map_smul, heig]
    exact smul_comm _ _ _
  · intro p
    change 0 ≤ ‖x‖⁻¹ * x p
    exact mul_nonneg (inv_nonneg.mpr hnormpos.le) (hnonneg p)

theorem unit_coordinate_sq_sum
    {k L : ℕ} {x : Jacobi.Space k L} (hx : ‖x‖ = 1) :
    (∑ p : Jacobi.Index k L, x p ^ 2) = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hx]
  norm_num

end Perron

end
noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace SpectralAsymptotics

theorem tridiagonal_quadratic_sum
    (d : ℕ) (c v : ℕ → ℝ) :
    (∑ p ∈ Finset.range (d + 1),
      ∑ q ∈ Finset.range (d + 1),
        (if p + 1 = q then c p
          else if q + 1 = p then c q else 0) * v q * v p) =
      2 * ∑ p ∈ Finset.range d, c p * v p * v (p + 1) := by
  have hpoint (p q : ℕ) :
      (if p + 1 = q then c p
        else if q + 1 = p then c q else 0) * v q * v p =
        (if p + 1 = q then c p * v q * v p else 0) +
        (if q + 1 = p then c q * v q * v p else 0) := by
    by_cases h₁ : p + 1 = q
    · have h₂ : ¬ q + 1 = p := by omega
      simp [h₁, h₂]
    · by_cases h₂ : q + 1 = p
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  have hupper :
      (∑ p ∈ Finset.range (d + 1),
        ∑ q ∈ Finset.range (d + 1),
          if p + 1 = q then c p * v q * v p else 0) =
        ∑ p ∈ Finset.range d, c p * v p * v (p + 1) := by
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ite_false, add_zero]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p < d := Finset.mem_range.mp hp
    simp [hp', mul_comm, mul_left_comm, mul_assoc]
  have hlower :
      (∑ p ∈ Finset.range (d + 1),
        ∑ q ∈ Finset.range (d + 1),
          if q + 1 = p then c q * v q * v p else 0) =
        ∑ p ∈ Finset.range d, c p * v p * v (p + 1) := by
    rw [Finset.sum_comm]
    calc
      (∑ q ∈ Finset.range (d + 1),
        ∑ p ∈ Finset.range (d + 1),
          if q + 1 = p then c q * v q * v p else 0) =
        ∑ q ∈ Finset.range (d + 1),
          ∑ p ∈ Finset.range (d + 1),
            if q + 1 = p then c q * v p * v q else 0 := by
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro p hp
              split_ifs <;> ring
      _ = _ := hupper
  calc
    (∑ p ∈ Finset.range (d + 1),
      ∑ q ∈ Finset.range (d + 1),
        (if p + 1 = q then c p
          else if q + 1 = p then c q else 0) * v q * v p) =
        ∑ p ∈ Finset.range (d + 1),
          ∑ q ∈ Finset.range (d + 1),
            ((if p + 1 = q then c p * v q * v p else 0) +
             (if q + 1 = p then c q * v q * v p else 0)) := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              exact hpoint p q
    _ =
        (∑ p ∈ Finset.range (d + 1),
          ∑ q ∈ Finset.range (d + 1),
            if p + 1 = q then c p * v q * v p else 0) +
        (∑ p ∈ Finset.range (d + 1),
          ∑ q ∈ Finset.range (d + 1),
            if q + 1 = p then c q * v q * v p else 0) := by
              simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ p ∈ Finset.range d, c p * v p * v (p + 1) := by
      rw [hupper, hlower]
      ring

def terminalIndicator (d m p : ℕ) : ℝ :=
  if d - m ≤ p then 1 else 0

theorem terminal_indicator_sum (d m : ℕ) (hm : m ≤ d) :
    (∑ p ∈ Finset.range (d + 1), terminalIndicator d m p) =
      (m : ℝ) + 1 := by
  have hsplit : d + 1 = (d - m) + (m + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst :
      (∑ p ∈ Finset.range (d - m), terminalIndicator d m p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p < d - m := Finset.mem_range.mp hp
    simp [terminalIndicator, Nat.not_le.mpr hp']
  rw [hfirst, zero_add]
  calc
    (∑ p ∈ Finset.range (m + 1),
      terminalIndicator d m (d - m + p)) =
        ∑ _p ∈ Finset.range (m + 1), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [terminalIndicator]
    _ = (m : ℝ) + 1 := by simp

theorem terminal_indicator_edge_sum
    (d m : ℕ) (hm : m ≤ d) (c : ℕ → ℝ) :
    (∑ p ∈ Finset.range d,
      c p * terminalIndicator d m p *
        terminalIndicator d m (p + 1)) =
      ∑ r ∈ Finset.range m, c (d - m + r) := by
  have hsplit : d = (d - m) + m := by omega
  rw [hsplit, Finset.sum_range_add]
  simp only [← hsplit]
  have hfirst :
      (∑ p ∈ Finset.range (d - m),
        c p * terminalIndicator d m p *
          terminalIndicator d m (p + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p < d - m := Finset.mem_range.mp hp
    simp [terminalIndicator, Nat.not_le.mpr hp']
  rw [hfirst, zero_add]
  apply Finset.sum_congr rfl
  intro p hp
  have h₁ : d - m ≤ d - m + p := by omega
  have h₂ : d - m ≤ d - m + p + 1 := by omega
  simp only [terminalIndicator, ite_eq_left h₁, ite_eq_left h₂, mul_one]

def terminalVector (k L m : ℕ) : Jacobi.Space k L :=
  WithLp.toLp 2
    (fun p : Fin (L - k + 1) => terminalIndicator (L - k) m p.val)

theorem terminalVector_last (k L m : ℕ) :
    terminalVector k L m (Fin.last (L - k)) = 1 := by
  change (if L - k - m ≤ L - k then (1 : ℝ) else 0) = 1
  simp

theorem terminalVector_ne_zero (k L m : ℕ) :
    terminalVector k L m ≠ 0 := by
  intro h
  have hx := congrArg
    (fun x : Jacobi.Space k L => x (Fin.last (L - k))) h
  simp [terminalVector_last] at hx

theorem terminalVector_norm_sq
    (k L m : ℕ) (hm : m ≤ L - k) :
    ‖terminalVector k L m‖ ^ 2 = (m : ℝ) + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change
    (∑ p : Fin (L - k + 1),
      terminalIndicator (L - k) m p.val ^ 2) = (m : ℝ) + 1
  have hsq (p : ℕ) :
      terminalIndicator (L - k) m p ^ 2 =
        terminalIndicator (L - k) m p := by
    simp [terminalIndicator]
  simp_rw [hsq]
  rw [Fin.sum_univ_eq_sum_range]
  exact terminal_indicator_sum (L - k) m hm

theorem terminalVector_inner
    (n k L m : ℕ) (hkl : k ≤ L) (hm : m ≤ L - k) :
    @inner ℝ (Jacobi.Space k L) _
        (Jacobi.operator n k L (terminalVector k L m))
        (terminalVector k L m) =
      2 * ∑ r ∈ Finset.range m,
        Gegenbauer.jacobiCoefficient n k (L - m + r) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ p : Fin (L - k + 1),
      (∑ q : Fin (L - k + 1),
        (if p.val + 1 = q.val then
          Gegenbauer.jacobiCoefficient n k (k + p.val)
        else if q.val + 1 = p.val then
          Gegenbauer.jacobiCoefficient n k (k + q.val)
        else 0) * terminalIndicator (L - k) m q.val) *
        terminalIndicator (L - k) m p.val) =
      2 * ∑ r ∈ Finset.range m,
        Gegenbauer.jacobiCoefficient n k (L - m + r)
  simp_rw [Finset.sum_mul]
  let f : ℕ → ℝ := fun p =>
    ∑ q : Fin (L - k + 1),
      (if p + 1 = q.val then
        Gegenbauer.jacobiCoefficient n k (k + p)
      else if q.val + 1 = p then
        Gegenbauer.jacobiCoefficient n k (k + q.val)
      else 0) * terminalIndicator (L - k) m q.val *
        terminalIndicator (L - k) m p
  change
    (∑ p : Fin (L - k + 1), f p.val) =
      2 * ∑ r ∈ Finset.range m,
        Gegenbauer.jacobiCoefficient n k (L - m + r)
  rw [Fin.sum_univ_eq_sum_range f]
  dsimp only [f]
  have hfin (p : ℕ) :
      (∑ q : Fin (L - k + 1),
        (if p + 1 = q.val then
          Gegenbauer.jacobiCoefficient n k (k + p)
        else if q.val + 1 = p then
          Gegenbauer.jacobiCoefficient n k (k + q.val)
        else 0) * terminalIndicator (L - k) m q.val *
          terminalIndicator (L - k) m p) =
        ∑ q ∈ Finset.range (L - k + 1),
          (if p + 1 = q then
            Gegenbauer.jacobiCoefficient n k (k + p)
          else if q + 1 = p then
            Gegenbauer.jacobiCoefficient n k (k + q)
          else 0) * terminalIndicator (L - k) m q *
            terminalIndicator (L - k) m p := by
    let g : ℕ → ℝ := fun q =>
      (if p + 1 = q then
        Gegenbauer.jacobiCoefficient n k (k + p)
      else if q + 1 = p then
        Gegenbauer.jacobiCoefficient n k (k + q)
      else 0) * terminalIndicator (L - k) m q *
        terminalIndicator (L - k) m p
    change (∑ q : Fin (L - k + 1), g q.val) =
      ∑ q ∈ Finset.range (L - k + 1), g q
    exact Fin.sum_univ_eq_sum_range g (L - k + 1)
  simp_rw [hfin]
  rw [tridiagonal_quadratic_sum]
  rw [terminal_indicator_edge_sum (L - k) m hm]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  omega

theorem terminalVector_rayleigh
    (n k L m : ℕ) (hkl : k ≤ L) (hm : m ≤ L - k) :
    Jacobi.rayleigh n k L (terminalVector k L m) =
      (2 * ∑ r ∈ Finset.range m,
        Gegenbauer.jacobiCoefficient n k (L - m + r)) /
          ((m : ℝ) + 1) := by
  rw [Jacobi.rayleigh_eq_inner,
    terminalVector_inner n k L m hkl hm,
    terminalVector_norm_sq k L m hm]

theorem terminal_edge_sum_le_top
    (n k L m : ℕ) (hkl : k ≤ L) (hm : m ≤ L - k) :
    (2 * ∑ r ∈ Finset.range m,
      Gegenbauer.jacobiCoefficient n k (L - m + r)) /
        ((m : ℝ) + 1) ≤
      Jacobi.topEigenvalue n k L := by
  rw [← terminalVector_rayleigh n k L m hkl hm]
  exact Jacobi.rayleigh_le_top n k L
    (terminalVector k L m) (terminalVector_ne_zero k L m)

end SpectralAsymptotics

end

end SpherePacking
