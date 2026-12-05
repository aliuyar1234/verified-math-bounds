import Dobrowolski.TraceField
import Dobrowolski.OrdinaryProfile
import Mathlib.Analysis.MeanInequalities

namespace Dobrowolski.OrbitDescent

open Finset Polynomial Real
open scoped ComplexConjugate

noncomputable def reflected (x : K) : K :=
  ((Complex.conjAe.restrictScalars ℚ).algebraicClosure x)⁻¹

theorem reflected_coe (x : K) : (reflected x : ℂ) = (conj (x:ℂ))⁻¹ := rfl

theorem reflected_twice (x : K) : reflected (reflected x) = x := by
  apply (algebraMap K ℂ).injective
  change (reflected (reflected x):ℂ) = (x:ℂ)
  simp only [reflected_coe,map_inv₀,Complex.conj_conj,inv_inv]

theorem reflected_mem {z x : K} (hr : IsConjRoot ℚ z⁻¹ z) (hx : x ∈ conjugates z) :
    reflected x ∈ conjugates z := by
  let c := (Complex.conjAe.restrictScalars ℚ).algebraicClosure
  have hc := (isConjRoot_of_algEquiv' x c).trans (mem_conjugates.mp hx)
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  apply mem_conjugates.mpr
  have he : reflected x = σ z⁻¹ := by change (c x)⁻¹=σ z⁻¹; rw [map_inv₀,hσ]
  rw [he]
  exact (isConjRoot_of_algEquiv' _ σ).trans hr

noncomputable def exterior (z : K) : Finset K := (conjugates z).filter (fun x => 1 < ‖(x:ℂ)‖)
noncomputable def interior (z : K) : Finset K := (conjugates z).filter (fun x => ‖(x:ℂ)‖ < 1)

theorem exterior_image {z : K} (hz : z ≠ 0) (hr : IsConjRoot ℚ z⁻¹ z) :
    (exterior z).image reflected = interior z := by
  classical
  have hm (x : K) : ‖(reflected x:ℂ)‖ = ‖(x:ℂ)‖⁻¹ := by rw [reflected_coe,norm_inv,Complex.norm_conj]
  ext x
  rw [mem_image]
  change (∃ a ∈ exterior z, reflected a=x) ↔ x ∈ (conjugates z).filter _
  rw [mem_filter]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact ⟨reflected_mem hr ha,by rw [hm]; exact inv_lt_one_of_one_lt₀ h⟩
  · rintro ⟨hx,h⟩
    have hne := (mem_conjugates.mp hx).symm.ne_zero hz
    have hp : 0 < ‖(x:ℂ)‖ := norm_pos_iff.mpr ((_root_.map_ne_zero (algebraMap K ℂ)).mpr hne)
    exact ⟨reflected x,mem_filter.mpr ⟨reflected_mem hr hx,by rw [hm]; exact (one_lt_inv₀ hp).mpr h⟩,
      reflected_twice x⟩

theorem off_circle_count {z : K} (hz : z ≠ 0) (hr : IsConjRoot ℚ z⁻¹ z) :
    ((conjugates z).filter (fun x : K => ‖(x:ℂ)‖ ≠ 1)).card = 2*(exterior z).card := by
  classical
  have he : (conjugates z).filter (fun x : K => ‖(x:ℂ)‖ ≠ 1) = exterior z ∪ interior z := by
    ext x
    simp only [exterior,interior,mem_union,mem_filter]
    constructor <;> intro H
    · rcases lt_or_gt_of_ne H.2 with h | h
      · exact Or.inr ⟨H.1,h⟩
      · exact Or.inl ⟨H.1,h⟩
    · rcases H with ⟨hx,h⟩ | ⟨hx,h⟩
      · exact ⟨hx,h.ne'⟩
      · exact ⟨hx,h.ne⟩
  have hd : Disjoint (exterior z) (interior z) := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2.asymm (mem_filter.mp h').2
  rw [he,card_union_of_disjoint hd,← exterior_image hz hr,
    card_image_of_injective _ (Function.LeftInverse.injective reflected_twice)]
  omega

/-- The sum of the logarithmic radii over the exterior roots is exactly
the logarithmic Mahler measure. -/
theorem exterior_log_sum {z : K} (hi : IsIntegral ℤ z) :
    ∑ x ∈ exterior z, log ‖(x:ℂ)‖ = log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  rw [← log_conjugates hi,exterior,Finset.sum_filter,
    ← Finset.sum_subtype (conjugates z) (fun _ => Iff.rfl) (fun x : K => log (max 1 ‖(x:ℂ)‖))]
  apply sum_congr rfl
  intro x _
  by_cases h : 1 < ‖(x:ℂ)‖
  · simp [h,max_eq_right h.le]
  · simp [h,max_eq_left (le_of_not_gt h)]

/-- Concavity of the logarithm bounds the total merged-pair correction
using just the number of exterior roots and their total logarithmic radius. -/
theorem exterior_log_mean {z : K} (hi : IsIntegral ℤ z) (hne : (exterior z).Nonempty) :
    ∑ x ∈ exterior z, log (2*log ‖(x:ℂ)‖) ≤
      (exterior z).card*log (2*log (mahlerMeasure (minpoly ℤ z))/(exterior z).card) := by
  let L := log (mahlerMeasure (minpoly ℤ z))
  let s := exterior z
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hu (x : K) (hx : x ∈ s) : 0 < log ‖(x:ℂ)‖ := log_pos (mem_filter.mp hx).2
  have hsum : ∑ x ∈ s, log ‖(x:ℂ)‖ = L := exterior_log_sum hi
  have hpos : 0 < L := hsum ▸ sum_pos hu hne
  let v := 2*L/s.card
  have hv : 0 < v := div_pos (by positivity) hc
  have hh (x : K) (hx : x ∈ s) : log (2*log ‖(x:ℂ)‖) ≤
      log v + (2*log ‖(x:ℂ)‖/v-1) := by
    have hu' : 0 < 2*log ‖(x:ℂ)‖ := mul_pos (by norm_num) (hu x hx)
    have h := log_le_sub_one_of_pos (div_pos hu' hv)
    rw [log_div hu'.ne' hv.ne'] at h
    linarith
  have ht := sum_le_sum hh
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_div,← mul_sum,hsum] at ht
  have he : 2*L/v = s.card := by dsimp [v]; field_simp
  simpa only [he,sub_self,add_zero] using ht

end Dobrowolski.OrbitDescent
