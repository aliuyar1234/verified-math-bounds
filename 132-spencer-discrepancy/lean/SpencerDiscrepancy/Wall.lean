import SpencerDiscrepancy.Conjugate
import SpencerDiscrepancy.Heat

/-! Continuum bounds from the endpoint tests in the heat majorant certificate. -/

namespace SpencerDiscrepancy

open Set
open Profile

theorem conjugate_convex {p : Profile.Data} (hp : Valid p) :
    ConvexOn ℝ (Ioi 0) (conjugate p hp) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let t := a*x+b*y
  have ht : 0 < t := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  let z := inverseSlope p hp t
  have hz : 0 ≤ z := (inverse_spec hp ht).1.le
  have h₁ := mul_le_mul_of_nonneg_left (conjugate_bound hp hx hz) ha
  have h₂ := mul_le_mul_of_nonneg_left (conjugate_bound hp hy hz) hb
  change regularizer p z - t*z ≤ _
  dsimp [t]
  linear_combination h₁ + h₂ - regularizer p z*hab

noncomputable def wallDual (g : ℝ → ℝ) (c r y : ℝ) : ℝ := (g ((c-y)/r)+g ((c+y)/r))/r

theorem wallDual_convex (g : ℝ → ℝ) (hg : ConvexOn ℝ (Ioi 0) g)
    {c r wall : ℝ} (hc : wall < c) (hr : 0 < r) :
    ConvexOn ℝ (Icc (-wall) wall) (wallDual g c r) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := hg.2 (show (c-x)/r ∈ Ioi 0 from div_pos (by linarith [hx.2]) hr)
    (show (c-y)/r ∈ Ioi 0 from div_pos (by linarith [hy.2]) hr) ha hb hab
  have h₂ := hg.2 (show (c+x)/r ∈ Ioi 0 from div_pos (by linarith [hx.1]) hr)
    (show (c+y)/r ∈ Ioi 0 from div_pos (by linarith [hy.1]) hr) ha hb hab
  simp only [smul_eq_mul] at *
  unfold wallDual
  have he₁ : (c-(a*x+b*y))/r = a*((c-x)/r)+b*((c-y)/r) := by
    field_simp
    linear_combination -c*hab
  have he₂ : (c+(a*x+b*y))/r = a*((c+x)/r)+b*((c+y)/r) := by
    field_simp
    linear_combination -c*hab
  rw [he₁,he₂]
  calc _ ≤ ((a*g ((c-x)/r)+b*g ((c-y)/r))+(a*g ((c+x)/r)+b*g ((c+y)/r)))/r :=
           div_le_div_of_nonneg_right (add_le_add h₁ h₂) hr.le
       _ = _ := by ring

/-- A secant of G is dominated by a lower supporting line of Q across the whole interval. -/
theorem secant_le_tangent (G Q : ℝ → ℝ) {a b slope : ℝ} (hab : a < b)
    (hg : ConvexOn ℝ (Icc a b) G)
    (hl : G a ≤ Q a) (hr : G b ≤ Q a+slope*(b-a))
    (ht : ∀ x ∈ Icc a b, Q a+slope*(x-a) ≤ Q x) :
    ∀ x ∈ Icc a b, G x ≤ Q x := by
  intro x hx
  let t := (x-a)/(b-a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  have he : t*(b-a) = x-a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have he' : (1-t)*a+t*b=x := by linarith
  have h := hg.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (sub_nonneg.mpr ht₁) ht₀ (by ring)
  simp only [smul_eq_mul,he'] at h
  apply (h.trans ?_).trans (ht x hx)
  linear_combination mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht₁) +
    mul_le_mul_of_nonneg_left hr ht₀ + slope*he

theorem heat_tangent (P : List Heat.Term) (curv : ∀ y, 0 ≤ Heat.eval (Heat.dy (Heat.dy P)) 0 y)
    (a x : ℝ) (hx : a ≤ x) :
    Heat.eval P 0 a + Heat.eval (Heat.dy P) 0 a*(x-a) ≤ Heat.eval P 0 x := by
  have he (Q : List Heat.Term) : deriv (Heat.eval Q 0) = Heat.eval (Heat.dy Q) 0 :=
    funext fun y ↦ (Heat.score_deriv Q 0 y).deriv
  have hc : ConvexOn ℝ univ (Heat.eval P 0) := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun y _ ↦ (Heat.score_deriv _ _ y).differentiableAt.differentiableWithinAt
    · rw [he]
      exact fun y _ ↦ (Heat.score_deriv _ _ y).differentiableAt.differentiableWithinAt
    · intro y _
      change 0 ≤ deriv (deriv (Heat.eval P 0)) y
      rw [he, he]
      exact curv y
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have hh := hc.le_slope_of_hasDerivAt (mem_univ a) (mem_univ x) hx (Heat.score_deriv P 0 a)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hx)] at hh
    linarith

theorem heat_interval {p : Profile.Data} (hp : Valid p) (P : List Heat.Term)
    (curv : ∀ y, 0 ≤ Heat.eval (Heat.dy (Heat.dy P)) 0 y) {a b : ℝ} (hab : a < b)
    (hl : -Heat.wall ≤ a) (hu : b ≤ Heat.wall)
    (ha : wallDual (conjugate p hp) (477/200) (9/10) a ≤ Heat.eval P 0 a)
    (hb : wallDual (conjugate p hp) (477/200) (9/10) b ≤
      Heat.eval P 0 a + Heat.eval (Heat.dy P) 0 a*(b-a)) {x : ℝ} (hx : x ∈ Icc a b) :
    wallDual (conjugate p hp) (477/200) (9/10) x ≤ Heat.eval P 0 x := by
  have hc := wallDual_convex _ (conjugate_convex hp) (wall := Heat.wall)
    (show Heat.wall < 477/200 by norm_num [Heat.wall]) (show (0:ℝ) < 9/10 by norm_num)
  exact secant_le_tangent _ _ hab (hc.subset (Icc_subset_Icc hl hu) (convex_Icc _ _)) ha hb
    (fun z hz ↦ heat_tangent P curv a z hz.1) x hx

theorem interval_union {F : ℝ → Prop} {a b c : ℝ}
    (hleft : ∀ x ∈ Icc a b, F x) (hright : ∀ x ∈ Icc b c, F x) : ∀ x ∈ Icc a c, F x := by
  intro x hx
  rcases le_total x b with h | h
  · exact hleft x ⟨hx.1,h⟩
  · exact hright x ⟨h,hx.2⟩


end SpencerDiscrepancy
