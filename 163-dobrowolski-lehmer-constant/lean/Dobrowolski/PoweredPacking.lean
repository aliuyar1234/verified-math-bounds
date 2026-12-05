import Dobrowolski.Signature

namespace Dobrowolski.TraceOrbit

open Finset Polynomial IntermediateField OrbitDescent Real

local instance (t : K) : NumberField ℚ⟮t⟯ where
  to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) t)

/-- The Blichfeldt branch of the discriminant estimate for every actual
powered polynomial, with the fraction of off-circle roots left explicit. -/
theorem powered_blichfeldt {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) {n : ℕ} (hn : 0 < n) :
    let d : ℝ := (minpoly ℤ z).natDegree
    let m := d/2
    let f := (exterior z).card/m
    1+log π+log (max 1 (1725/1000-(2065/1000)*f))-
      (2+3*log (m+1)+2*log 41)/m ≤ log ‖((minpoly ℤ (z^n)).map (Int.castRingHom ℂ)).discr‖/d := by
  classical
  let F := ℚ⟮traceValue z⟯
  let m := Module.finrank ℚ F
  let d := (minpoly ℤ z).natDegree
  let k := (exterior z).card
  have ht := trace_integral hi hr
  have hdim : m=(minpoly ℤ (traceValue z)).natDegree := by
    change Module.finrank ℚ ℚ⟮traceValue z⟯ = _
    rw [adjoin.finrank (ht.tower_top (A := ℚ)),minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ht,
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
  have he : d=m*2 := hdim ▸ trace_degree hi hr hz hnt
  have he' : (d:ℝ) = (m:ℝ)*2 := by exact_mod_cast he
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨r,hcard,hreal⟩ := real_embeddings_of_circle hr hz hnt
  have hall := card_filter_add_card_filter_not (s := conjugates z) (fun x : K => ‖(x:ℂ)‖=1)
  change (onCircle z).card + ((conjugates z).filter (fun x : K => ‖(x:ℂ)‖≠1)).card = _ at hall
  rw [off_circle_count hz hr,conjugates_card z hi] at hall
  change (onCircle z).card + 2*k = d at hall
  have hcnt : (m:ℝ) ≤ r.card+k := by exact_mod_cast (show m ≤ r.card+k by omega)
  let q := max (m:ℝ) (1725/1000*(r.card:ℝ)-340/1000*((m:ℝ)-r.card))
  have hq : max 1 (1725/1000-2065/1000*((k:ℝ)/m)) ≤ q/m := by
    apply max_le
    · exact (le_div_iff₀ hm).mpr (by simpa only [one_mul] using le_max_left (m:ℝ) _)
    · apply (le_div_iff₀ hm).mpr
      apply le_trans _ (le_max_right ..)
      field_simp
      nlinarith only [hcnt, mul_le_mul_of_nonneg_right hcnt hm.le]
  have hlog := log_le_log (zero_lt_one.trans_le (le_max_left ..)) hq
  have hF := TraceLattice.blichfeldt_discriminant_floor F r (fun σ hσ u => hreal σ hσ u)
  change m*(1+log π+log (q/m))-(2+3*log (m+1:ℝ)+2*log 41) ≤ _ at hF
  have hD := common_field_discriminant hi hr hz hnt hs hd hn
  have hpos : 0 < |(NumberField.discr F:ℝ)| := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hl := log_le_log (sq_pos_of_pos hpos) hD
  rw [log_pow] at hl
  change 1+log π+log (max 1 (1725/1000-2065/1000*((k:ℝ)/((d:ℝ)/2))))-
    (2+3*log ((d:ℝ)/2+1)+2*log 41)/((d:ℝ)/2) ≤ _/(d:ℝ)
  rw [he',mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0),le_div_iff₀ (by positivity)]
  let B : ℝ := 2+3*log ((m:ℝ)+1)+2*log 41
  let Z : ℝ := 1+log π+log (max 1 (1725/1000-2065/1000*((k:ℝ)/m)))
  change (Z-B/m)*((m:ℝ)*2) ≤ _
  have hscale : (Z-B/m)*((m:ℝ)*2) = 2*((m:ℝ)*Z-B) := by field_simp
  rw [hscale]
  have hZ : Z ≤ 1+log π+log (q/m) := add_le_add_right hlog _
  have hF' := (sub_le_sub_right (mul_le_mul_of_nonneg_left hZ hm.le) B).trans hF
  exact (mul_le_mul_of_nonneg_left hF' (by norm_num : (0:ℝ) ≤ 2)).trans (by simpa only [Nat.cast_ofNat] using hl)

end Dobrowolski.TraceOrbit
