module

public import FEI.Axis

/-! A coordinate changes a linear score by a fixed amount, so its two
threshold sections are comparable in one direction on the entire cube. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Finset
open scoped Classical
variable {a : Cube}

theorem LinearScore.axis_change {w : Fn a} (hw : LinearScore w) (i : Axis a) :
    ∃ c : ℝ, ∀ x, i.slice w true x = i.slice w false x + c := by
  induction hw with
  | nil => exact isEmptyElim i
  | single v =>
    refine ⟨v,fun _ => ?_⟩
    change v * lit true = v * lit false + v
    simp [lit]
  | @pair a b f g _ _ ih ig =>
    cases i with
    | inl i =>
      obtain ⟨c,hc⟩ := ih i
      refine ⟨c,?_⟩
      rintro ⟨x,y⟩
      change i.slice f true x + g y = i.slice f false x + g y + c
      rw [hc]
      ring
    | inr i =>
      obtain ⟨c,hc⟩ := ig i
      refine ⟨c,?_⟩
      rintro ⟨x,y⟩
      change f x + i.slice g true y = f x + i.slice g false y + c
      rw [hc]
      ring

theorem Threshold.axis_unate {f : Fn a} (hf : Threshold f) (i : Axis a) :
    (∀ x, i.slice f false x ≤ i.slice f true x) ∨
    (∀ x, i.slice f true x ≤ i.slice f false x) := by
  obtain ⟨w,t,hw,h⟩ := hf
  obtain ⟨c,hc⟩ := hw.axis_change i
  have he (z : Bool) (x) : i.slice f z x = if t ≤ i.slice w z x then 1 else 0 :=
    h (i.split.symm (z,x))
  rcases le_total 0 c with h₁|h₁
  · left
    intro x
    rw [he,he,hc]
    split <;> split <;> linarith
  · right
    intro x
    rw [he,he,hc]
    split <;> split <;> linarith

private theorem diff_ordered {l h : Fn a} (hl : Boolean l) (hh : Boolean h)
    (ho : ∀ x, l x ≤ h x) (q : Law a) :
    pivotMass q l h = mean q h - mean q l := by
  unfold pivotMass mean U
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sub_mul]
  have hx := ho x
  rcases hl x with h₁|h₁ <;> rcases hh x with h₂|h₂ <;>
    simp [diff,h₁,h₂] at hx ⊢
  linarith

theorem Threshold.axis_abs {f : Fn a} (hf : Threshold f) (i : Axis a) (q : Law i.rest) :
    |mean q (i.slice f true) - mean q (i.slice f false)| =
      pivotMass q (i.slice f false) (i.slice f true) := by
  have hl := i.slice_boolean hf.boolean false
  have hh := i.slice_boolean hf.boolean true
  have H := pivot_mean_le q hl hh
  refine le_antisymm H ?_
  rcases hf.axis_unate i with ho|ho
  · rw [diff_ordered hl hh ho q]
    exact le_abs_self _
  · have hs (l h : Fn i.rest) : pivotMass q l h = pivotMass q h l := by
      unfold pivotMass
      simp only [diff]
      congr 1
      funext x
      ring
    rw [hs,diff_ordered hh hl ho q,abs_sub_comm]
    exact le_abs_self _

theorem pivot_same (p : Law a) (g : Fn a) : pivotMass p g g = 0 := by
  simp [pivotMass,diff,mean,U_const]

/-- At every small pivot the singleton contribution times the squared
cutoff is bounded by the coordinate influence. -/
theorem small_axis {l h : Fn a} (hl : Boolean l) (hh : Boolean h)
    (p : Law a) (x : Bias) {u : ℝ} (hsmall : pivotMass p l h * u^2 ≤ 1) :
    bitVar x * (mean p h - mean p l)^2 * u^2 ≤ bitVar x * pivotMass p l h := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bitVar_nn x)
  have he := pivot_mean_le p hl hh
  have hp := (abs_nonneg _).trans he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg u),
    mul_le_mul_of_nonneg_left hsmall hp]

end FEI
