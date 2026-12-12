module

public import Track175.TripleLaw

@[expose] public section

/-! The signed triangle comparison for the actual periodic test set.
The fourth point is tested on both the set and its complement. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Set Triangle
open scoped Classical
set_option maxHeartbeats 1500000

variable {A : Set Torus} {p : ℝ}

theorem four_E {u v w z : Sample → ℝ} (hu : Good u) (hv : Good v) (hw : Good w) (hz : Good z) :
    E A (u-v-w+z) = E A u - E A v - E A w + E A z := by
  have h := hu.integrable.sub hv.integrable
  unfold E
  rw [integral_add' (h.sub hw.integrable) hz.integrable, integral_sub' h hw.integrable,
    integral_sub' hu.integrable hv.integrable, add_div,sub_div,sub_div]

theorem quad_hit (A : Set Torus) (p : ℝ) (u v w : Space) (s : Sample) :
    0 ≤ Triangle.quad (X A p u s) (X A p v s) (X A p w s) := by
  have hf (x : Space) : ∃ b, X A p x s = flag b := by
    unfold X
    split
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨i,hi⟩ := hf u
  obtain ⟨j,hj⟩ := hf v
  obtain ⟨k,hk⟩ := hf w
  rw [hi,hj,hk]
  exact quad_nonneg _ _ _

theorem triple_value {a b c : ℕ} {u v : Space} (hA : MeasurableSet A)
    (hu : ‖u‖ = (a:ℝ)/1000) (hv : ‖v‖ = (b:ℝ)/1000) (hw : ‖u-v‖ = (c:ℝ)/1000) :
    E A (X A p 0 * (X A p u * X A p v)) = routed (T p A) a b c :=
  (Represents.routed_eq (p := p) (a := a) (b := b) (c := c) (x := triple p A u v)
    ⟨u,v,hu,hv,hw,rfl⟩ hA).symm

theorem cut_holds (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ)
    {c : Cut} (hc : Realized c) : Cut.Holds (F p A) (T p A) c := by
  obtain ⟨u,v,w,hu,hv,hw,hv',hw',hz⟩ := hc
  let a := X A p u
  let b := X A p v
  let d := X A p w
  let o := X A p 0
  let q := a - a*b - a*d + b*d
  have h0 : Good o := good hA p _
  have h1 : Good a := good hA p _
  have h2 : Good b := good hA p _
  have h3 : Good d := good hA p _
  have h12 := h1.mul h2
  have h13 := h1.mul h3
  have h23 := h2.mul h3
  have hq : E A q = 1 - F p A c.v - F p A c.w + F p A c.z := by
    rw [show q = a - a*b - a*d + b*d from rfl, four_E h1 h12 h13 h23]
    unfold a b d F
    rw [single hA hd,pair hA hd,pair hA hd,pair hA hd,
      norm_sub_rev v u,norm_sub_rev w u,norm_sub_rev w v,hv',hw',hz]
  have ho : E A (o*q) = cutExpr (F p A) (T p A) c := by
    unfold q
    rw [mul_add,mul_sub,mul_sub,four_E (h0.mul h1) (h0.mul h12) (h0.mul h13) (h0.mul h23)]
    unfold o a b d
    rw [pair hA hd, sub_zero,hu,triple_value hA hu hv hv',triple_value hA hu hw hw',
      triple_value hA hv hw hz]
    rfl
  have hn : ∀ s, 0 ≤ q s := fun s => quad_hit A p u v w s
  have hi : Integrable q μ :=
    ((h1.integrable.sub h12.integrable).sub h13.integrable).add h23.integrable
  have hp : Integrable (o*q) μ := by
    unfold q
    rw [mul_add,mul_sub,mul_sub]
    exact (((h0.mul h1).integrable.sub (h0.mul h12).integrable).sub
      (h0.mul h13).integrable).add (h0.mul h23).integrable
  unfold Cut.Holds
  rw [← hq,← ho]
  split
  · exact div_le_div_of_nonneg_right (integral_mono hp hi fun s =>
      mul_le_of_le_one_left (hn s) (h0.2 s).2) hd.le
  · exact E_nonneg fun s => mul_nonneg (h0.2 s).1 (hn s)

theorem triangle_cost (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    value (T p A) links ≤ (uppers.map (upperScalar (F p A))).sum +
      (cuts.map (cutScalar (F p A))).sum :=
  triple_cost (T_nonneg _ _) (upper_bounds (upper hA hd p))
    (fun c hc => cut_holds hA hd p (realized_cuts c hc))

end Track175.Occupation
