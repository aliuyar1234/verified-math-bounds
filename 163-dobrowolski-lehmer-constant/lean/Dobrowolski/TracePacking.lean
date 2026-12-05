import Dobrowolski.Packing
import Mathlib.MeasureTheory.Group.FundamentalDomain

namespace Dobrowolski

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

private theorem color_available {G : Type*} (e : Finset G) (prior : G → Fin (e.card+1)) :
    ∃ k : Fin (e.card+1), k ∉ e.image prior := by
  classical
  have hc : (e.image prior).card < (univ : Finset (Fin (e.card+1))).card := by
    simpa using Nat.lt_succ_of_le (Finset.card_image_le (s := e) (f := prior))
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨k,hk⟩

/-- A symmetric list of forbidden differences needs at most one more color
than the number of entries, across the entire countable additive group. -/
theorem color_exceptional_differences {G : Type*} [AddCommGroup G] [Countable G]
    (e : Finset G) (hs : ∀ a ∈ e, -a ∈ e) :
    ∃ color : G → Fin (e.card+1), ∀ x y, x ≠ y → x-y ∈ e → color x ≠ color y := by
  classical
  obtain ⟨rank,hr⟩ := Countable.exists_injective_nat G
  let prior (x : G) (previous : ∀ y : G, rank y < rank x → Fin (e.card+1)) (a : G) :=
    if h : rank (x-a) < rank x then previous (x-a) h else 0
  let step (x : G) previous := (color_available e (prior x previous)).choose
  let color := (measure rank).wf.fix step
  have hlt (x y : G) (hxy : rank y < rank x) (hmem : x-y ∈ e) : color x ≠ color y := by
    have hg : color x = step x (fun y _ => color y) := WellFounded.fix_eq ..
    rw [hg]
    let f := prior x (fun y _ => color y)
    have hf := (color_available e f).choose_spec
    intro he
    apply hf
    refine mem_image.mpr ⟨x-y,hmem,?_⟩
    change f (x-y) = step x (fun y _ => color y)
    simpa [f, prior, hxy] using he.symm
  refine ⟨color, fun x y hxy hmem => ?_⟩
  rcases lt_or_gt_of_ne (hr.ne hxy) with h | h
  · exact (hlt y x h (by simpa using hs _ hmem)).symm
  · exact hlt x y h hmem

/-- Sum the pointwise Blichfeldt inequality over the color classes. -/
theorem colored_blichfeldt_weight_sum {G E : Type*} [AddCommGroup G] [Countable G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e s : Finset G)
    (hs : ∀ a ∈ e, -a ∈ e) (v : G → E) {D : ℝ} (hD : 0 < D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i-j ∉ e → D ≤ ‖v i - v j‖) :
    ∑ i ∈ s, max 0 (1-2*‖v i‖^2/D^2) ≤ (e.card : ℝ)+1 := by
  classical
  obtain ⟨c,hc⟩ := color_exceptional_differences e hs
  rw [← sum_fiberwise s c]
  calc _ ≤ ∑ _ : Fin (e.card+1), (1:ℝ) := by
         apply sum_le_sum
         intro k _
         apply blichfeldt_weight_sum _ v hD
         intro i hi j hj hij
         obtain ⟨hi, hci⟩ := mem_filter.mp hi
         obtain ⟨hj, hcj⟩ := mem_filter.mp hj
         exact hsep _ hi _ hj hij (fun h => hc i j hij h (hci.trans hcj.symm))
       _ = _ := by simp

/-- Integrating a uniform local multiplicity bound gives the corresponding
lower bound on the measure of a fundamental domain, with no cube limit. -/
theorem packing_fundamental_domain {G E : Type*} [AddGroup G] [Countable G] [AddAction G E]
    [MeasurableSpace E] [MeasurableConstVAdd G E] {μ : Measure E} [VAddInvariantMeasure G E μ]
    {F : Set E} (hF : IsAddFundamentalDomain G F μ) (w : E → ℝ≥0∞) (hw : Measurable w)
    (C : ℝ≥0∞) (hit : ∀ x : E, ∀ s : Finset G, ∑ g ∈ s, w (g +ᵥ x) ≤ C) :
    ∫⁻ x, w x ∂μ ≤ C*μ F := by
  rw [hF.lintegral_eq_tsum'' w, ← lintegral_tsum (μ := μ.restrict F)
    (f := fun (g : G) (x : E) => w (g +ᵥ x)) (fun g => (hw.comp (measurable_const_vadd g)).aemeasurable)]
  calc _ ≤ ∫⁻ _ in F, C ∂μ := by
         apply lintegral_mono
         intro x
         change (∑' g : G, w (g +ᵥ x)) ≤ C
         rw [ENNReal.tsum_eq_iSup_sum]
         exact iSup_le (hit x)
       _ = _ := by simp

/-- The extra coordinate lifts a Euclidean ball to a sphere. Separation
bounds the dot product of the lifted points. -/
theorem sphere_lift_inner_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : E} {R D s : ℝ} (hv : ‖v‖^2 ≤ R^2) (hw : ‖w‖^2 ≤ R^2)
    (hD : 0 ≤ D) (hsep : D ≤ ‖v-w‖) (hR : 2*R^2*(1-s) = D^2) :
    inner ℝ v w + Real.sqrt (R^2-‖v‖^2) * Real.sqrt (R^2-‖w‖^2) ≤ s*R^2 := by
  have h := pow_le_pow_left₀ hD hsep 2
  rw [norm_sub_sq_real] at h
  nlinarith only [h, hR, Real.sq_sqrt (sub_nonneg.mpr hv), Real.sq_sqrt (sub_nonneg.mpr hw),
    sq_nonneg (Real.sqrt (R^2-‖v‖^2)-Real.sqrt (R^2-‖w‖^2))]

end Dobrowolski
