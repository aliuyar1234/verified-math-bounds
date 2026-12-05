import Dobrowolski.Spherical.Upstream.Certificate

/-!
Finite spherical-code estimates adapted from OpenAI's ten-proofs, MetricCodes.lean.
Revision 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6. Distributed under the Apache
License, Version 2.0. See the accompanying LICENSE file.
-/

namespace SpherePacking

noncomputable section

set_option autoImplicit false

namespace JacobiSymmetrization

open SpherePacking.Gegenbauer

theorem harmonicDimension_scaled_choose
    {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    (n - 2) * harmonicDimension n i =
      (2 * i + n - 2) * (n + i - 3).choose i := by
  cases i with
  | zero =>
      simp [harmonicDimension]
  | succ i =>
      have htop : n + i - 1 = (n + i - 2) + 1 := by omega
      have hshift : n + (i + 1) - 3 = n + i - 2 := by omega
      have hfactor : 2 * (i + 1) + n - 2 = n + 2 * i := by omega
      have hsub : n + i - 2 - i = n - 2 := by omega
      have hnsub : n - 2 + 2 = n := by omega
      have hchoose := Nat.choose_succ_right_eq (n + i - 2) i
      rw [hsub] at hchoose
      simp only [harmonicDimension]
      rw [htop, Nat.choose_succ_succ, hshift, hfactor]
      simp only [Nat.succ_eq_add_one] at hchoose ⊢
      nlinarith

theorem harmonicDimension_cross_mul
    {n : ℕ} (hn : 3 ≤ n) (i : ℕ) :
    harmonicDimension n i * (2 * i + n) * (i + n - 2) =
      harmonicDimension n (i + 1) * (2 * i + n - 2) * (i + 1) := by
  have hnpos : 0 < n - 2 := by omega
  have hchoose :
      (n + i - 3).choose i * (n + i - 2) =
        (n + i - 2).choose (i + 1) * (i + 1) := by
    have h := Nat.add_one_mul_choose_eq (n + i - 3) i
    have htop : n + i - 3 + 1 = n + i - 2 := by omega
    rw [htop] at h
    simpa [mul_comm] using h
  have hnext := harmonicDimension_scaled_choose hn (i + 1)
  have hfactor : 2 * (i + 1) + n - 2 = 2 * i + n := by omega
  have hshift : n + (i + 1) - 3 = n + i - 2 := by omega
  rw [hfactor, hshift] at hnext
  apply Nat.mul_left_cancel hnpos
  calc
    (n - 2) *
        (harmonicDimension n i * (2 * i + n) * (i + n - 2)) =
      ((n - 2) * harmonicDimension n i) *
        (2 * i + n) * (i + n - 2) := by ring
    _ = ((2 * i + n - 2) * (n + i - 3).choose i) *
        (2 * i + n) * (i + n - 2) := by
          rw [harmonicDimension_scaled_choose hn i]
    _ = (2 * i + n - 2) * (2 * i + n) *
        ((n + i - 3).choose i * (n + i - 2)) := by
          have hindex : i + n - 2 = n + i - 2 := by omega
          rw [hindex]
          ring
    _ = (2 * i + n - 2) * (2 * i + n) *
        ((n + i - 2).choose (i + 1) * (i + 1)) := by
          rw [hchoose]
    _ = ((n - 2) * harmonicDimension n (i + 1)) *
        (2 * i + n - 2) * (i + 1) := by
          rw [hnext]
          ring
    _ = (n - 2) *
        (harmonicDimension n (i + 1) *
          (2 * i + n - 2) * (i + 1)) := by ring

end JacobiSymmetrization

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace SourceJacobiWeights

theorem positiveRadicalSymmetrization
    {d e a b p q r : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r)
    (hcross : d * q * b = e * p * a) :
    (r / (a * p)) * Real.sqrt d =
      (r / Real.sqrt (a * b * p * q)) * Real.sqrt e := by
  have hrad : 0 < a * b * p * q := by positivity
  have hsquare :
      ((r / (a * p)) * Real.sqrt d) ^ 2 =
        ((r / Real.sqrt (a * b * p * q)) *
          Real.sqrt e) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le,
      Real.sq_sqrt he.le, div_pow, div_pow,
      Real.sq_sqrt hrad.le]
    field_simp [ha.ne', hb.ne', hp.ne', hq.ne']
    linear_combination r ^ 2 * hcross
  have hleft : 0 ≤ (r / (a * p)) * Real.sqrt d := by
    positivity
  have hright : 0 ≤
      (r / Real.sqrt (a * b * p * q)) * Real.sqrt e := by
    positivity
  nlinarith

theorem alphaSq_sqrt_harmonicDimension
    {n k i : ℕ} (hn : 3 ≤ n) (hki : k ≤ i) :
    Gegenbauer.alphaSq n k i *
        Real.sqrt (Gegenbauer.harmonicDimension n i : ℝ) =
      Gegenbauer.jacobiCoefficient n k i *
        Real.sqrt (Gegenbauer.harmonicDimension n (i + 1) : ℝ) := by
  have hnreal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hireal : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hkreal : (k : ℝ) ≤ i := by exact_mod_cast hki
  have hd : (0 : ℝ) < Gegenbauer.harmonicDimension n i := by
    exact_mod_cast
      Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) i
  have he : (0 : ℝ) < Gegenbauer.harmonicDimension n (i + 1) := by
    exact_mod_cast
      Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) (i + 1)
  have ha : 0 < (i : ℝ) + 1 := by positivity
  have hb : 0 < (i : ℝ) + n - 2 := by linarith
  have hp : 0 < 2 * (i : ℝ) + n - 2 := by linarith
  have hq : 0 < 2 * (i : ℝ) + n := by linarith
  have hr : 0 ≤
      ((i : ℝ) - k + 1) * ((i : ℝ) + k + n - 2) := by
    have hkzero : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (by linarith)
  have hcross0 :=
    JacobiSymmetrization.harmonicDimension_cross_mul hn i
  have hcross :
      (Gegenbauer.harmonicDimension n i : ℝ) *
          (2 * (i : ℝ) + n) * ((i : ℝ) + n - 2) =
        (Gegenbauer.harmonicDimension n (i + 1) : ℝ) *
          (2 * (i : ℝ) + n - 2) * ((i : ℝ) + 1) := by
    have hh := congrArg (fun z : ℕ => (z : ℝ)) hcross0
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub (show 2 ≤ i + n by omega),
      Nat.cast_sub (show 2 ≤ 2 * i + n by omega)] at hh
    convert hh using 1
    ring
  exact positiveRadicalSymmetrization hd he ha hb hp hq hr hcross

theorem betaSq_sqrt_harmonicDimension
    {n k i : ℕ} (hn : 3 ≤ n) (hki : k ≤ i) :
    Gegenbauer.betaSq n k (i + 1) *
        Real.sqrt (Gegenbauer.harmonicDimension n (i + 1) : ℝ) =
      Gegenbauer.jacobiCoefficient n k i *
        Real.sqrt (Gegenbauer.harmonicDimension n i : ℝ) := by
  have hnreal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hireal : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hkreal : (k : ℝ) ≤ i := by exact_mod_cast hki
  have hd : (0 : ℝ) < Gegenbauer.harmonicDimension n i := by
    exact_mod_cast
      Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) i
  have he : (0 : ℝ) < Gegenbauer.harmonicDimension n (i + 1) := by
    exact_mod_cast
      Gegenbauer.harmonicDimension_pos (by omega : 2 ≤ n) (i + 1)
  have ha : 0 < (i : ℝ) + 1 := by positivity
  have hb : 0 < (i : ℝ) + n - 2 := by linarith
  have hp : 0 < 2 * (i : ℝ) + n - 2 := by linarith
  have hq : 0 < 2 * (i : ℝ) + n := by linarith
  have hr : 0 ≤
      ((i : ℝ) - k + 1) * ((i : ℝ) + k + n - 2) := by
    have hkzero : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (by linarith)
  have hcross0 :=
    JacobiSymmetrization.harmonicDimension_cross_mul hn i
  have hcross :
      (Gegenbauer.harmonicDimension n i : ℝ) *
          (2 * (i : ℝ) + n) * ((i : ℝ) + n - 2) =
        (Gegenbauer.harmonicDimension n (i + 1) : ℝ) *
          (2 * (i : ℝ) + n - 2) * ((i : ℝ) + 1) := by
    have hh := congrArg (fun z : ℕ => (z : ℝ)) hcross0
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub (show 2 ≤ i + n by omega),
      Nat.cast_sub (show 2 ≤ 2 * i + n by omega)] at hh
    convert hh using 1
    ring
  have h := positiveRadicalSymmetrization
    he hd hb ha hq hp hr hcross.symm
  unfold Gegenbauer.betaSq Gegenbauer.jacobiCoefficient
  push_cast
  convert h using 1 <;> ring_nf

def sourceChannelCoefficient
    (n k L : ℕ) (m i : Jacobi.Index k L) : ℝ :=
  if i.val + 1 = m.val then
    Gegenbauer.alphaSq n k (k + i.val)
  else if m.val + 1 = i.val then
    Gegenbauer.betaSq n k (k + i.val)
  else
    0

theorem jacobiMatrix_mul_sqrt_harmonicDimension
    {n k L : ℕ} (hn : 3 ≤ n)
    (m i : Jacobi.Index k L) :
    Gegenbauer.jacobiMatrix n k L m i *
        Real.sqrt (Gegenbauer.harmonicDimension n (k + m.val) : ℝ) =
      sourceChannelCoefficient n k L m i *
        Real.sqrt (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
  by_cases hupper : i.val + 1 = m.val
  · have hlower : m.val + 1 ≠ i.val := by omega
    have hdegree : k + m.val = k + i.val + 1 := by omega
    simpa [Gegenbauer.jacobiMatrix, sourceChannelCoefficient,
      hupper, hlower, hdegree] using
      (alphaSq_sqrt_harmonicDimension hn
        (show k ≤ k + i.val by omega)).symm
  · by_cases hlower : m.val + 1 = i.val
    · have hdegree : k + i.val = k + m.val + 1 := by omega
      simpa [Gegenbauer.jacobiMatrix, sourceChannelCoefficient,
        hupper, hlower, hdegree] using
        (betaSq_sqrt_harmonicDimension hn
          (show k ≤ k + m.val by omega)).symm
    · simp [Gegenbauer.jacobiMatrix, sourceChannelCoefficient,
        hupper, hlower]

theorem finiteGramRecurrenceWeight_eigenrecurrence
    {n k L : ℕ} (hn : 3 ≤ n)
    (v : Jacobi.Space k L) (eigenvalue : ℝ)
    (heigen : Jacobi.operator n k L v = eigenvalue • v)
    (m : Jacobi.Index k L) :
    (∑ i : Jacobi.Index k L,
      sourceChannelCoefficient n k L m i *
        finiteGramRecurrenceWeight n k L v i) =
      eigenvalue * finiteGramRecurrenceWeight n k L v m := by
  classical
  have hcoordinate := congrArg
    (fun z : Jacobi.Space k L => z m) heigen
  change
    (∑ i : Jacobi.Index k L,
      Gegenbauer.jacobiMatrix n k L m i * v i) =
      eigenvalue * v m at hcoordinate
  calc
    (∑ i : Jacobi.Index k L,
      sourceChannelCoefficient n k L m i *
        finiteGramRecurrenceWeight n k L v i) =
      (∑ i : Jacobi.Index k L,
        (Gegenbauer.jacobiMatrix n k L m i * v i) *
          Real.sqrt
            (Gegenbauer.harmonicDimension n (k + m.val) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold finiteGramRecurrenceWeight
        have h := jacobiMatrix_mul_sqrt_harmonicDimension hn m i
        calc
          sourceChannelCoefficient n k L m i *
              (Real.sqrt
                (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) * v i) =
            (sourceChannelCoefficient n k L m i *
              Real.sqrt
                (Gegenbauer.harmonicDimension n (k + i.val) : ℝ)) * v i := by
                ring
          _ = (Gegenbauer.jacobiMatrix n k L m i *
                Real.sqrt
                  (Gegenbauer.harmonicDimension n (k + m.val) : ℝ)) *
                v i := by
                  rw [← h]
          _ = (Gegenbauer.jacobiMatrix n k L m i * v i) *
                Real.sqrt
                  (Gegenbauer.harmonicDimension n (k + m.val) : ℝ) := by
                  ring
    _ = (∑ i : Jacobi.Index k L,
          Gegenbauer.jacobiMatrix n k L m i * v i) *
        Real.sqrt
          (Gegenbauer.harmonicDimension n (k + m.val) : ℝ) := by
        rw [Finset.sum_mul]
    _ = eigenvalue * finiteGramRecurrenceWeight n k L v m := by
        rw [hcoordinate]
        unfold finiteGramRecurrenceWeight
        ring

theorem jacobiMatrix_adjacent_pos
    {n k L : ℕ} (hn : 3 ≤ n)
    (p q : Jacobi.Index k L)
    (hadjacent : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    0 < Gegenbauer.jacobiMatrix n k L p q := by
  rcases hadjacent with hforward | hbackward
  · exact Gegenbauer.jacobiMatrix_upper_pos hn p q hforward
  · have hnot : p.val + 1 ≠ q.val := by omega
    simpa [Gegenbauer.jacobiMatrix, hnot, hbackward] using
      Gegenbauer.jacobiCoefficient_pos hn
        (show k ≤ k + q.val by omega)

theorem sourceChannelCoefficient_pos_of_adjacent
    {n k L : ℕ} (hn : 3 ≤ n)
    (m i : Jacobi.Index k L)
    (hadjacent : m.val + 1 = i.val ∨ i.val + 1 = m.val) :
    0 < sourceChannelCoefficient n k L m i := by
  have hsource_dimension :
      0 < Real.sqrt
        (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Gegenbauer.harmonicDimension_pos
      (show 2 ≤ n by omega) (k + i.val)
  have htarget_dimension :
      0 < Real.sqrt
        (Gegenbauer.harmonicDimension n (k + m.val) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast Gegenbauer.harmonicDimension_pos
      (show 2 ≤ n by omega) (k + m.val)
  have hproduct :
      0 < sourceChannelCoefficient n k L m i *
        Real.sqrt
          (Gegenbauer.harmonicDimension n (k + i.val) : ℝ) := by
    rw [← jacobiMatrix_mul_sqrt_harmonicDimension hn m i]
    exact mul_pos
      (jacobiMatrix_adjacent_pos hn m i hadjacent)
      htarget_dimension
  exact (mul_pos_iff_of_pos_right hsource_dimension).mp hproduct

theorem nonnegative_eigenvector_zero_propagates
    {n k L : ℕ} (hn : 3 ≤ n)
    (v : Jacobi.Space k L) (eigenvalue : ℝ)
    (heigen : Jacobi.operator n k L v = eigenvalue • v)
    (hnonnegative : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (p q : Jacobi.Index k L)
    (hp : v p = 0)
    (hadjacent : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    v q = 0 := by
  classical
  have hcoordinate := congrArg
    (fun z : Jacobi.Space k L => z p) heigen
  change
    (∑ i : Jacobi.Index k L,
      Gegenbauer.jacobiMatrix n k L p i * v i) =
      eigenvalue * v p at hcoordinate
  rw [hp, mul_zero] at hcoordinate
  have hterms :
      ∀ i ∈ (Finset.univ : Finset (Jacobi.Index k L)),
        0 ≤ Gegenbauer.jacobiMatrix n k L p i * v i := by
    intro i _
    apply mul_nonneg
    · simpa [Jacobi.matrix] using
        Perron.matrix_entry_nonneg hn k L p i
    · exact hnonnegative i
  have hterm : Gegenbauer.jacobiMatrix n k L p q * v q = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hcoordinate
      q (Finset.mem_univ q)
  exact (mul_eq_zero.mp hterm).resolve_left
    (jacobiMatrix_adjacent_pos hn p q hadjacent).ne'

theorem nonnegative_eigenvector_coordinate_pos
    {n k L : ℕ} (hn : 3 ≤ n)
    (v : Jacobi.Space k L) (eigenvalue : ℝ)
    (heigen : Jacobi.operator n k L v = eigenvalue • v)
    (hnonnegative : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (hnonzero : v ≠ 0)
    (i : Jacobi.Index k L) :
    0 < v i := by
  rcases (hnonnegative i).eq_or_lt with hzero | hpositive
  · exfalso
    apply hnonzero
    apply PiLp.ext
    intro q
    change v q = 0
    have hchain :
        ∀ distance : ℕ,
          ∀ q : Jacobi.Index k L,
            Nat.dist i.val q.val = distance → v q = 0 := by
      intro distance
      induction distance using Nat.strong_induction_on with
      | h distance ih =>
          intro q hdistance
          by_cases hequal : i.val = q.val
          · have hiq : i = q := Fin.ext hequal
            simpa [hiq] using hzero.symm
          · by_cases hforward : i.val < q.val
            · let previous : Jacobi.Index k L :=
                ⟨q.val - 1, by have hq := q.isLt; omega⟩
              have hprevious_distance :
                  Nat.dist i.val previous.val < distance := by
                rw [Nat.dist_eq_sub_of_le
                  (show i.val ≤ previous.val by
                    dsimp [previous]
                    omega)]
                rw [Nat.dist_eq_sub_of_le
                  (Nat.le_of_lt hforward)] at hdistance
                dsimp [previous]
                omega
              have hprevious_zero : v previous = 0 :=
                ih (Nat.dist i.val previous.val)
                  hprevious_distance previous rfl
              exact nonnegative_eigenvector_zero_propagates
                hn v eigenvalue heigen hnonnegative previous q
                hprevious_zero (Or.inl (by
                  dsimp [previous]
                  omega))
            · have hbackward : q.val < i.val := by omega
              let next : Jacobi.Index k L :=
                ⟨q.val + 1, by have hi := i.isLt; omega⟩
              have hnext_distance :
                  Nat.dist i.val next.val < distance := by
                rw [Nat.dist_eq_sub_of_le_right
                  (show next.val ≤ i.val by
                    dsimp [next]
                    omega)]
                rw [Nat.dist_eq_sub_of_le_right
                  (Nat.le_of_lt hbackward)] at hdistance
                dsimp [next]
                omega
              have hnext_zero : v next = 0 :=
                ih (Nat.dist i.val next.val)
                  hnext_distance next rfl
              exact nonnegative_eigenvector_zero_propagates
                hn v eigenvalue heigen hnonnegative next q
                hnext_zero (Or.inr (by
                  dsimp [next]))
    exact hchain (Nat.dist i.val q.val) q rfl
  · exact hpositive

theorem finiteGramRecurrenceWeight_pos_of_eigenvector
    {n k L : ℕ} (hn : 3 ≤ n)
    (v : Jacobi.Space k L) (eigenvalue : ℝ)
    (heigen : Jacobi.operator n k L v = eigenvalue • v)
    (hnonnegative : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (hnonzero : v ≠ 0)
    (i : Jacobi.Index k L) :
    0 < finiteGramRecurrenceWeight n k L v i := by
  unfold finiteGramRecurrenceWeight
  apply mul_pos
  · apply Real.sqrt_pos.mpr
    exact_mod_cast
      Gegenbauer.harmonicDimension_pos
        (show 2 ≤ n by omega) (k + i.val)
  · exact nonnegative_eigenvector_coordinate_pos
      hn v eigenvalue heigen hnonnegative hnonzero i

theorem nonnegative_eigenvalue_pos_of_lt
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L)
    (v : Jacobi.Space k L) (eigenvalue : ℝ)
    (heigen : Jacobi.operator n k L v = eigenvalue • v)
    (hnonnegative : ∀ i : Jacobi.Index k L, 0 ≤ v i)
    (hnonzero : v ≠ 0) :
    0 < eigenvalue := by
  classical
  let p : Jacobi.Index k L := ⟨0, by omega⟩
  let q : Jacobi.Index k L := ⟨1, by omega⟩
  have hp : 0 < v p :=
    nonnegative_eigenvector_coordinate_pos
      hn v eigenvalue heigen hnonnegative hnonzero p
  have hq : 0 < v q :=
    nonnegative_eigenvector_coordinate_pos
      hn v eigenvalue heigen hnonnegative hnonzero q
  have hentry : 0 < Gegenbauer.jacobiMatrix n k L p q := by
    apply jacobiMatrix_adjacent_pos hn p q
    exact Or.inl (by rfl)
  have hterms :
      ∀ i ∈ (Finset.univ : Finset (Jacobi.Index k L)),
        0 ≤ Gegenbauer.jacobiMatrix n k L p i * v i := by
    intro i _
    exact mul_nonneg
      (by simpa [Jacobi.matrix] using
        Perron.matrix_entry_nonneg hn k L p i)
      (hnonnegative i)
  have hsum :
      0 < ∑ i : Jacobi.Index k L,
        Gegenbauer.jacobiMatrix n k L p i * v i := by
    apply Finset.sum_pos' hterms
    exact ⟨q, Finset.mem_univ q, mul_pos hentry hq⟩
  have hcoordinate := congrArg
    (fun z : Jacobi.Space k L => z p) heigen
  change
    (∑ i : Jacobi.Index k L,
      Gegenbauer.jacobiMatrix n k L p i * v i) =
      eigenvalue * v p at hcoordinate
  rw [hcoordinate] at hsum
  exact (mul_pos_iff_of_pos_right hp).mp hsum

end SourceJacobiWeights

end

noncomputable section

set_option autoImplicit false

namespace HarmonicPerronPositivity

open HarmonicCertificateAssembly

theorem harmonicPerronWeights_ne_zero
    (n k L : ℕ) (hn : 3 ≤ n) :
    harmonicPerronWeights n k L hn ≠ 0 := by
  intro hzero
  have hunit := harmonicPerronWeights_unit n k L hn
  rw [hzero, norm_zero] at hunit
  norm_num at hunit

theorem harmonicRecurrenceWeight_pos
    (n k L : ℕ) (hn : 3 ≤ n)
    (i : Jacobi.Index k L) :
    0 < harmonicRecurrenceWeight n k L hn i := by
  exact SourceJacobiWeights.finiteGramRecurrenceWeight_pos_of_eigenvector
    hn (harmonicPerronWeights n k L hn)
    (Jacobi.topEigenvalue n k L)
    (harmonicPerronWeights_eigenvector n k L hn)
    (harmonicPerronWeights_nonneg n k L hn)
    (harmonicPerronWeights_ne_zero n k L hn) i

theorem harmonicFibreAmplitudes_pos
    (n k L : ℕ) (hn : 3 ≤ n)
    (i : Jacobi.Index k L) :
    0 < harmonicFibreAmplitudes n k L hn i := by
  rw [harmonicFibreAmplitudes_apply]
  unfold finiteGramFibreAmplitude
  apply Real.sqrt_pos.mpr
  exact div_pos (harmonicRecurrenceWeight_pos n k L hn i)
    (harmonicRecurrenceNormalization_pos n k L hn)

theorem topEigenvalue_pos_of_lt
    {n k L : ℕ} (hn : 3 ≤ n) (hkl : k < L) :
    0 < Jacobi.topEigenvalue n k L := by
  exact SourceJacobiWeights.nonnegative_eigenvalue_pos_of_lt
    hn hkl (harmonicPerronWeights n k L hn)
    (Jacobi.topEigenvalue n k L)
    (harmonicPerronWeights_eigenvector n k L hn)
    (harmonicPerronWeights_nonneg n k L hn)
    (harmonicPerronWeights_ne_zero n k L hn)

end HarmonicPerronPositivity

end

end SpherePacking
