import Polya.Numbers
import Mathlib.Tactic

namespace Polya.Dual

def dotMoments (v : ℕ → Int) (X : ℕ → ℝ) : ℝ :=
  (v 0:ℝ)*X 0 + (((List.range 34).map fun i => (v (i+1):ℝ)*X (i+1)).sum) + (v 35:ℝ)*X 35

noncomputable def score (s : Spec) (tail : Bool) (k : ℕ) (X : Fin 6 → ℕ → ℝ)
    (L R : Poly) (adj : Fin 6 → Poly) : ℝ :=
  (∑ h : Fin 6, dotMoments (entryAt L R (adj h) (stepNum s tail) (stepDen s tail) k h) (X h)) /
    (den s tail:ℝ)

noncomputable def baseScore (s : Spec) (tail : Bool) (k : ℕ) (X : Fin 6 → ℕ → ℝ) (base : Poly) :=
  score s tail k X (cellBase base tail) (cellBase base tail) (fun _ => blank)

/-- X holds the Bernstein-weighted moments of the 35 labels and the constant.
In the inverse-radius chart the measure includes the fourth-power energy weight. -/
structure Primal (s : Spec) where
  M : ℝ
  X : Bool → ℕ → Fin 6 → ℕ → ℝ
  positive : ∀ t k h, 0 ≤ X t k h 0
  entryBounds : ∀ t k h j, j < 34 →
    (if s.signs[j+1]! = 1 then 0 else -X t k h 0) ≤ X t k h (j+1) ∧
    X t k h (j+1) ≤ X t k h 0
  volume : ∀ k h, X false k h 35 = (cellVolume s k h:ℝ)
  cap : ∀ k h, X false k h 0 ≤ ((finiteCap s k * cellVolume s k h:ℚ):ℝ)
  tailEnergy : ∑ k : Fin s.tailCount, ∑ h : Fin 6, X true k h 0 ≤ M
  /-- All signed exact links and all global row-square tests. -/
  global : ∀ w F, M ≤
    (∑ k : Fin s.finiteCount, baseScore s false k (X false k) (s.base w F)) +
    (∑ k : Fin s.tailCount, baseScore s true k (X true k) (s.base w F))
  /-- The endpoint tests have nonnegative interpolation weights. Each additional
  homogeneous test has its own nonnegative Bernstein basis weight. -/
  localPositive : ∀ t k (P : Poly) (L R : Factors) (A : Fin 6 → Factors), P.size = 180 →
    baseScore s t k (X t k) P ≤ score s t k (X t k)
      (addTests (cellBase P t) (cellSystem s t) L)
      (addTests (cellBase P t) (cellSystem s t) R)
      (fun h => addTests blank s.homogeneousTests (A h))

private theorem supported_le (v sign : Int) (x f : ℝ) (_hf : 0 ≤ f)
    (hx : (if sign = 1 then 0 else -f) ≤ x) (hu : x ≤ f) :
    (v:ℝ)*x ≤ (supported sign v:ℝ)*f := by
  by_cases hs : sign = 1
  · simp [supported, hs] at hx ⊢
    by_cases hv : 0 ≤ v
    · simp [max_eq_right (show (0:ℝ) ≤ v by exact_mod_cast hv)]
      exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast hv)
    · have hvr : (v:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hv)
      simp [max_eq_left hvr]
      exact mul_nonpos_of_nonpos_of_nonneg hvr hx
  · simp [hs] at hx
    have heq : supported sign v = |v| := by simp [supported, hs]
    rw [heq, Int.cast_abs]
    exact (le_abs_self _).trans ((abs_mul (v:ℝ) x).symm ▸
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hx,hu⟩) (abs_nonneg _))

private theorem list_support (s : Spec) (P : Primal s) (t : Bool) (k : ℕ) (h : Fin 6)
    (v : ℕ → Int) (I : List ℕ) (hI : ∀ j ∈ I, j < 34) :
    ((I.map fun i => (v (i+1):ℝ)*P.X t k h (i+1)).sum) ≤
    (((I.map fun i => supported s.signs[i+1]! (v (i+1))).sum : Int):ℝ)*P.X t k h 0 := by
  induction I with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    have hj := P.entryBounds t k h j (hI j (by simp))
    exact add_le_add (supported_le _ _ _ _ (P.positive ..) hj.1 hj.2)
      (ih (fun i hi => hI i (by simp [hi])))

private theorem one_control (s : Spec) (P : Primal s) (t : Bool) (k : ℕ) (h : Fin 6)
    (base : Poly) (w : Cell s base t k) :
    dotMoments (entryAt w.left.poly w.right.poly (w.fix h).poly (stepNum s t) (stepDen s t) k h)
      (P.X t k h) ≤ (w.residual h:ℝ)*P.X t k h 0+(w.constant h:ℝ)*P.X t k h 35 := by
  let v := entryAt w.left.poly w.right.poly (w.fix h).poly (stepNum s t) (stepDen s t) k h
  have H := list_support s P t k h v (List.range 34) (by simp)
  have hc := (w.checked h).1
  change max 0 (v 0 + _) = _ at hc
  have bound := le_max_right (0:Int) (v 0+((List.range 34).map fun i => supported s.signs[i+1]! (v (i+1))).sum)
  rw [hc] at bound
  have B := mul_le_mul_of_nonneg_right (show (v 0:ℝ)+(((List.range 34).map fun i => supported s.signs[i+1]! (v (i+1))).sum : Int) ≤ (w.residual h:ℝ) by exact_mod_cast bound)
    (P.positive t k h)
  change (v 0:ℝ)*_ + _ + (v 35:ℝ)*_ ≤ _
  have K : v 35 = w.constant h := (w.checked h).2
  rw [K]
  dsimp only [v] at H B ⊢
  linarith only [H,B]

private theorem residual_nonneg {s base t k} (w : Cell s base t k) (h : Fin 6) :
    0 ≤ w.residual h := by rw [← (w.checked h).1]; exact le_max_left .. 

private theorem local_score {s : Spec} (P : Primal s) {t : Bool} {k : ℕ}
    {base : Poly} (w : Cell s base t k) (hWidth : base.size = 180) (hd : 0 < den s t) :
    baseScore s t k (P.X t k) base ≤
    (∑ h : Fin 6, ((w.residual h:ℝ)*P.X t k h 0+(w.constant h:ℝ)*P.X t k h 35))/(den s t:ℝ) := by
  have loc := P.localPositive t k base w.left.rows w.right.rows (fun h => (w.fix h).rows) hWidth
  simp_rw [w.left.valid, w.right.valid, (w.fix _).valid] at loc
  refine loc.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => one_control s P t k h base w)
    (by exact_mod_cast hd.le))

theorem finite_cell_cost {s : Spec} (P : Primal s) {k base} (w : Cell s base false k)
    (hWidth : base.size = 180) (hd : 0 < den s false) : baseScore s false k (P.X false k) base ≤ (finiteCost w:ℝ) := by
  refine (local_score P w hWidth hd).trans ?_
  unfold finiteCost
  push_cast
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hd.le)
  apply Finset.sum_le_sum
  intro h _
  rw [P.volume, add_mul, mul_assoc]
  apply add_le_add_left
  simpa only [Rat.cast_mul] using mul_le_mul_of_nonneg_left (P.cap k h)
    (show (0:ℝ) ≤ w.residual h by exact_mod_cast residual_nonneg w h)

theorem tail_cell_cost {s : Spec} (P : Primal s) {k base} (w : Cell s base true k)
    (hWidth : base.size = 180) (hd : 0 < den s true) (ε : ℚ)
    (hz : ∀ h, w.constant h = 0)
    (he : ∀ h, (w.residual h:ℚ) ≤ ε * den s true) :
    baseScore s true k (P.X true k) base ≤ (ε:ℝ)*∑ h : Fin 6, P.X true k h 0 := by
  refine (local_score P w hWidth hd).trans ((div_le_iff₀ (by exact_mod_cast hd)).2 ?_)
  simp only [hz, Int.cast_zero, zero_mul, add_zero]
  rw [mul_right_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast he h) (P.positive ..)

end Polya.Dual

