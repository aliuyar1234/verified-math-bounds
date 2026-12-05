import Dobrowolski.GramMerge
import Dobrowolski.GramOrthogonal

namespace Dobrowolski

open Finset Nat Matrix

/-- The factor indexed by j in J(a). -/
noncomputable def gramCost (j : ℕ) : ℝ :=
  (2*j+1:ℝ)*(((2*j).factorial:ℝ)/j.factorial)^2

noncomputable def gramJ (a : ℕ) : ℝ := ∏ j ∈ range a, gramCost j

private noncomputable def correction (N j : ℕ) : ℝ :=
  ∏ i ∈ range j, (1-((i+1:ℝ)/(N:ℝ))^2)

theorem gramCost_pos (j : ℕ) : 0 < gramCost j := by
  dsimp [gramCost]
  positivity

theorem gramJ_pos (a : ℕ) : 0 < gramJ a :=
  Finset.prod_pos fun i _ => gramCost_pos i

private theorem centered_factorial {N j : ℕ} (hj : j < N) :
    (((N+j).descFactorial (2*j+1):ℕ):ℝ) = N^(2*j+1)*correction N j := by
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [show N+(j+1) = (N+j)+1 by omega, show 2*(j+1)+1 = (2*j+1+1)+1 by omega,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega), ih (by omega)]
    rw [show correction N (j+1) = correction N j*(1-((j+1:ℝ)/N)^2) by
      simp only [correction,prod_range_succ]]
    push_cast
    rw [pow_succ _ (2*j+1+1),pow_succ _ (2*j+1)]
    field_simp
    ring

private theorem gram_term {N j : ℕ} (hj : j < N) :
    ((N+j).choose (2*j+1):ℝ)/(2*j).choose j =
      (N:ℝ)^(2*j+1)/gramCost j * correction N j := by
  have hc : ((N+j).descFactorial (2*j+1):ℝ) =
      ((2*j+1).factorial:ℝ)*(N+j).choose (2*j+1) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (N+j) (2*j+1)
  have he : (((2*j).choose j:ℕ):ℝ) * j.factorial * j.factorial = (2*j).factorial := by
    exact_mod_cast (show (2*j).choose j * j.factorial*j.factorial = (2*j).factorial by
      simpa only [two_mul] using Nat.add_choose_mul_factorial_mul_factorial j j)
  have hpos : (0:ℝ) < (2*j).choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*j)
  rw [centered_factorial hj,Nat.factorial_succ] at hc
  push_cast at hc
  have hcost := gramCost_pos j
  unfold gramCost at hcost ⊢
  field_simp
  nlinarith only [hc,he,congrArg (fun z : ℝ => z*((N+j).choose (2*j+1):ℝ)*(2*j+1)*
    ((2*j).factorial:ℝ)) he, congrArg (fun z : ℝ => z*((2*j).choose j:ℝ)*(j.factorial:ℝ)^2) hc]

noncomputable def gramAtOne (N a : ℕ) : ℝ :=
  (((derivativeBlock N a 1).conjTranspose * derivativeBlock N a 1).det).re

theorem gramAtOne_choose {N a : ℕ} (ha : a ≤ N) :
    gramAtOne N a = ∏ j ∈ range a, ((N+j).choose (2*j+1):ℝ)/(2*j).choose j := by
  let B := GramOrthogonal.binomialBlock N a
  let f := Rat.castHom ℂ
  have he : derivativeBlock N a 1 = B.map f := by
    ext i j
    simp [derivativeBlock,B,GramOrthogonal.binomialBlock,f]
  have ht : (B.map f).conjTranspose = B.transpose.map f := by
    ext i j
    simp [f]
  have hm : ((B.transpose*B).map f).det = f (B.transpose*B).det := (f.map_det _).symm
  rw [gramAtOne,he,ht, ← Matrix.map_mul, hm]
  change ((↑((GramOrthogonal.binomialBlock N a).transpose * GramOrthogonal.binomialBlock N a).det : ℂ)).re = _
  rw [GramOrthogonal.gram_binomialBlock ha]
  rw [Fin.prod_univ_eq_prod_range (fun j => (((N+j).choose (j+j+1):ℚ)/(j+j).choose j))]
  rw [← Complex.ofReal_ratCast, Complex.ofReal_re, Rat.cast_prod]
  simp [two_mul]


private theorem sum_odd (a : ℕ) : ∑ j ∈ range a, (2*j+1) = a^2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,ih]; ring

theorem gramAtOne_eq {N a : ℕ} (ha : a ≤ N) :
    gramAtOne N a = (N:ℝ)^(a^2)/gramJ a * ∏ j ∈ range a, correction N j := by
  rw [gramAtOne_choose ha, ← sum_odd, ← prod_pow_eq_pow_sum, gramJ, ← prod_div_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun j hj => gram_term ((mem_range.mp hj).trans_le ha)

private theorem correction_step {N i : ℕ} (hi : i < N) :
    0 ≤ 1-((i+1:ℝ)/(N:ℝ))^2 ∧ 1-((i+1:ℝ)/(N:ℝ))^2 ≤ 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : (i+1:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hi)
  have := pow_le_pow_left₀ (by positivity : 0 ≤ (i+1:ℝ)/N) h 2
  constructor <;> nlinarith [sq_nonneg ((i+1:ℝ)/N)]

private theorem correction_nonneg {N j : ℕ} (hj : j ≤ N) : 0 ≤ correction N j :=
  prod_nonneg fun _ hi => (correction_step ((mem_range.mp hi).trans_le hj)).1

private theorem correction_le_one {N j : ℕ} (hj : j ≤ N) : correction N j ≤ 1 :=
  Finset.prod_le_one₀ (fun _ hi => (correction_step ((mem_range.mp hi).trans_le hj)).1)
    (fun _ hi => (correction_step ((mem_range.mp hi).trans_le hj)).2)

theorem gramAtOne_le {N a : ℕ} (ha : a ≤ N) :
    gramAtOne N a ≤ (N:ℝ)^(a^2)/gramJ a := by
  rw [gramAtOne_eq ha]
  apply mul_le_of_le_one_right (div_nonneg (by positivity) (gramJ_pos _).le)
  exact Finset.prod_le_one₀ (fun i hi => correction_nonneg ((mem_range.mp hi).le.trans ha))
    (fun i hi => correction_le_one ((mem_range.mp hi).le.trans ha))

private theorem correction_antitone {N j k : ℕ} (hj : j ≤ k) (hk : k ≤ N) :
    correction N k ≤ correction N j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [correction, prod_range_add]
  apply mul_le_of_le_one_right (correction_nonneg (by omega : j ≤ N))
  apply Finset.prod_le_one₀
  · intro i hi
    have := mem_range.mp hi
    exact (correction_step (by omega : j+i < N)).1
  · intro i hi
    have := mem_range.mp hi
    exact (correction_step (by omega : j+i < N)).2

/-- Relative Gram gain when merging two blocks of the same size, with
denominators cleared. The finite correction can only improve this gain. -/
theorem gram_double_block {N r : ℕ} (hr : 2*r ≤ N) :
    gramAtOne N (2*r)*gramJ (2*r) ≤
      gramAtOne N r ^ 2 * gramJ r ^ 2 * (N:ℝ)^(2*r^2) := by
  let c (a : ℕ) := ∏ j ∈ range a, correction N j
  have hc : c (2*r) ≤ c r ^ 2 := by
    change (∏ j ∈ range (2*r), correction N j) ≤ _
    rw [two_mul,prod_range_add,pow_two]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ hj => correction_nonneg (by
      have := mem_range.mp hj; omega))
    apply Finset.prod_le_prod₀
    · intro i hi
      have := mem_range.mp hi
      exact correction_nonneg (by omega)
    · intro i hi
      have := mem_range.mp hi
      exact correction_antitone (by omega) (by omega)
  have he (a : ℕ) (h : a ≤ N) : gramAtOne N a*gramJ a = (N:ℝ)^(a^2)*c a := by
    rw [gramAtOne_eq h]
    dsimp [c]
    field_simp [(gramJ_pos a).ne']
  rw [he _ hr, ← mul_pow, he r (by omega), mul_pow ((N:ℝ)^(r^2)) (c r), ← pow_mul]
  have hp : (N:ℝ)^((2*r)^2) = (N:ℝ)^(r^2*2)*(N:ℝ)^(2*r^2) := by
    rw [← pow_add]; congr 1; ring
  rw [hp]
  calc _ ≤ ((N:ℝ)^(r^2*2)*(N:ℝ)^(2*r^2))*c r^2 :=
             mul_le_mul_of_nonneg_left hc (by positivity)
       _ = _ := by ring

end Dobrowolski
