import Grothendieck.Preprocess
import Mathlib.Analysis.Convex.Combination

open scoped BigOperators

namespace Grothendieck

theorem gram_convex (m n : ℕ) : Convex ℝ {X : Fin m → Fin n → ℂ | Gram X} := by
  intro X hX Y hY a b ha hb hab
  have hb' : b ≤ 1 := by linarith
  have he : a = 1-b := by linarith
  subst a
  change Gram _
  convert! hX.mix hY b hb hb' using 1
  funext i j
  simp [Complex.real_smul]

/-- A signed finite helper polynomial with coefficient budget at most one. -/
theorem Gram.polynomial {m n : ℕ} {X : Fin m → Fin n → ℂ} (hX : Gram X)
    {k : ℕ} (p : Fin k → ℝ) (hp : ∑ j, |p j| ≤ 1) :
    Gram (fun a b => ∑ j, (p j : ℂ)*Grothendieck.grade j.val (X a b)) := by
  let W : Fin (k+1) → ℝ := Fin.cases (1-∑ j, |p j|) (fun j => |p j|)
  let Z (j : Fin k) (a : Fin m) (b : Fin n) :=
    if 0 ≤ p j then Grothendieck.grade j.val (X a b) else -Grothendieck.grade j.val (X a b)
  let Y : Fin (k+1) → Fin m → Fin n → ℂ := Fin.cases 0 Z
  have hz : Gram (0 : Fin m → Fin n → ℂ) := by
    convert! hX.mix hX.neg (1/2) (by norm_num) (by norm_num) using 1
    funext a b
    push_cast
    simp
    ring
  have hY (i) : Gram (Y i) := by
    refine Fin.cases hz (fun j => ?_) i
    by_cases h : 0 ≤ p j
    · simpa only [Y, Fin.cases_succ, Z, ite_eq_left h] using hX.grade j.val
    · simpa only [Y, Fin.cases_succ, Z, ite_eq_right h] using (hX.grade j.val).neg
  have hW (i) : 0 ≤ W i := Fin.cases (sub_nonneg.mpr hp) (fun j => abs_nonneg _) i
  have sumW : ∑ j, W j = 1 := by simp [W, Fin.sum_univ_succ]
  have hmem := (gram_convex m n).sum_mem (t := Finset.univ) (w := W) (z := Y)
    (fun i _ => hW i) sumW (fun i _ => hY i)
  change Gram _ at hmem
  convert! hmem using 1
  funext a b
  simp only [Fin.sum_univ_succ, W,Y,Fin.cases_zero,Fin.cases_succ, Pi.zero_apply, mul_zero, zero_add,
    Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 0 ≤ p j
  · simp [Z,h,abs_of_nonneg h]
  · simp [Z,h,abs_of_neg (lt_of_not_ge h)]

theorem RoundingKernel.mixture {k : ℕ} (F : Fin k → ℂ → ℂ) (w : Fin k → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hF : ∀ j, RoundingKernel (F j)) :
    RoundingKernel (fun z => ∑ j, (w j : ℂ)*F j z) := by
  intro m n M X hX S hS
  have he : objective M (fun a b => ∑ j, (w j : ℂ)*F j (X a b)) =
      ∑ j, (w j : ℂ)*objective M (fun a b => F j (X a b)) := by
    simp only [objective, Finset.mul_sum]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rw [he]
  calc
    _ ≤ ∑ j, ‖(w j : ℂ)*objective M (fun a b => F j (X a b))‖ := norm_sum_le _ _
    _ ≤ ∑ j, w j*S := Finset.sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hF j M X hX S hS) (hw j)
    _ = S := by rw [← Finset.sum_mul,hs,one_mul]

end Grothendieck
