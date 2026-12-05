import Polya.Radial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Real

namespace Polya

noncomputable def radialDensity (d : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  d*r^(d-1)*f r

/-- The normalized radial volume n r^(n-1) dr becomes p t^(p-1) dt. -/
theorem radial_substitution {d s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    let q := s⁻¹
    let H := radialDensity d f
    let G := radialDensity (d/s) (fun t => f (t^q))
    (IntegrableOn G (Ioi 0) ↔ IntegrableOn H (Ioi 0)) ∧
    (∫ t in Ioi (0:ℝ), G t) = ∫ r in Ioi (0:ℝ), H r := by
  intro q H G
  have hq : 0 < q := inv_pos.mpr hs
  have eqn (t : ℝ) (ht : 0 < t) :
      (q*t^(q-1)) • H (t^q) = G t := by
    dsimp [G,H,radialDensity]
    rw [← Real.rpow_mul ht.le]
    have hpow : t^(q-1)*t^(q*(d-1)) = t^(d/s-1) := by
      rw [← Real.rpow_add ht]
      congr 1
      dsimp [q]; ring
    calc
      _ = (q*d)*(t^(q-1)*t^(q*(d-1)))*f (t^q) := by ring
      _ = _ := by rw [hpow]; dsimp [q]; ring
  have heq : (fun t : ℝ => (q*t^(q-1)) • H (t^q)) =ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using eqn t ht
  constructor
  · refine (integrable_congr heq).symm.trans ?_
    simpa [IntegrableOn, abs_of_pos hq] using integrableOn_Ioi_comp_rpow_iff H hq.ne'
  · exact (integral_congr_ae heq).symm.trans (integral_comp_rpow_Ioi_of_pos hq)

theorem radial_profile_bound (n l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l) (f : ℝ → ℝ) :
    let s : ℝ := 2*(l:ℝ)
    let p : ℝ := n/s
    let H := radialDensity n f
    let E := radialDensity n (fun r => r^s*f r)
    let M := ∫ r in Ioi (0:ℝ), H r
    IntegrableOn H (Ioi 0) → IntegrableOn E (Ioi 0) →
    (∀ r, 0 < r → 0 ≤ f r ∧ f r ≤ min 1 (1/r^s)) →
    (∫ r in Ioi (0:ℝ), E r) ≤ M → 0 < M →
    p/(p+1)*(1+8/(33*(2*p+1)^2)) ≤ M^(-s/(n:ℝ)) ∧
    (n:ℝ)/(n+s) < p/(p+1)*(1+8/(33*(2*p+1)^2)) := by
  intro s p H E M hH hE hc henergy hM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show n > 0 by omega)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show l > 0 by omega)
  have hs : 0 < s := by dsimp [s]; positivity
  let F := fun t : ℝ => f (t^s⁻¹)
  let G := radialDensity p F
  have hmass := radial_substitution (d := n) hs f
  have hg : IntegrableOn G (Ioi 0) := hmass.1.mpr hH
  have heqm : (∫ t in Ioi (0:ℝ), G t) = M := hmass.2
  have hpow (t : ℝ) (ht : 0 < t) : (t^s⁻¹)^s = t := by
    rw [← Real.rpow_mul ht.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have htrans := radial_substitution (d := n) hs (fun r => r^s*f r)
  have hcong : radialDensity p (fun t => (t^s⁻¹)^s*f (t^s⁻¹)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => t*G t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    dsimp [G,F,radialDensity]
    rw [hpow t ht]; ring
  have hEg : IntegrableOn (fun t => t*G t) (Ioi 0) :=
    (integrable_congr hcong).mp (htrans.1.mpr hE)
  have hine : (∫ t in Ioi (0:ℝ), t*G t) ≤ ∫ t in Ioi (0:ℝ), G t := by
    rw [← integral_congr_ae hcong, htrans.2, heqm]; exact henergy
  have hcap (t : ℝ) (ht : 0 < t) : 0 ≤ F t ∧ F t ≤ min 1 (1/t) := by
    simpa [F,hpow t ht] using hc (t^s⁻¹) (Real.rpow_pos_of_pos ht _)
  have bound := polyharmonic_closed_form_bound n l hn hl F hg hEg hcap hine (heqm ▸ hM)
  change _ ≤ (∫ t in Ioi (0:ℝ), G t)^(-(1/p)) ∧ _ at bound
  rw [heqm] at bound
  have hex : -s/(n:ℝ) = -(1/p) := by dsimp [p]; field_simp
  rw [hex]; exact bound

end Polya

