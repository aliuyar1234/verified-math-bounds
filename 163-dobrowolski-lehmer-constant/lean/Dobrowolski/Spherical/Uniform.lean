import Dobrowolski.SignatureSlope

namespace Dobrowolski

open Finset Polynomial IntermediateField OrbitDescent TraceOrbit Real Module NumberField

/-- A signature-sensitive field discriminant estimate with a uniform
constant above a given trace dimension. -/
def UniformTraceFloor (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], k ≤ finrank ℚ F →
    ∀ r : Finset (F →ₐ[ℚ] ℂ), (∀ σ ∈ r, ∀ x : 𝓞 F, (σ (x:F)).im = 0) →
    let m : ℝ := finrank ℚ F
    let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
    m*(δ+log (q/m)) ≤ log |(discr F:ℝ)|

private theorem log_error_mono {k m : ℝ} (hk : exp 1 ≤ k) (hm : k ≤ m) :
    log (m+1)/m ≤ (log k+1/k)/k := by
  have hk₀ := (exp_pos 1).trans_le hk
  have hm₀ := hk₀.trans_le hm
  have h := log_le_sub_one_of_pos (by positivity : 0 < (m+1)/m)
  rw [log_div (by positivity) hm₀.ne'] at h
  have hle : log (m+1) ≤ log m+1/k := by
    have H := one_div_le_one_div_of_le hk₀ hm
    rw [add_div,div_self hm₀.ne'] at h
    linarith
  have hb := Real.log_div_self_antitoneOn hk (hk.trans hm) hm
  change log m/m ≤ log k/k at hb
  calc _ ≤ (log m+1/k)/m := div_le_div_of_nonneg_right hle hm₀.le
       _ = log m/m+(1/k)/m := add_div .. 
       _ ≤ log k/k+(1/k)/k := add_le_add hb (div_le_div_of_nonneg_left (by positivity) hk₀ hm)
       _ = _ := (add_div ..).symm

/-- This comparison freezes the gamma and coloring errors at the bottom of a dimension range. -/
theorem trace_error_mono {k m C b : ℝ} (hk : 3 ≤ k) (hkm : k ≤ m) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    (C+b*log (m+1))/m ≤ (C+b*(log k+1/k))/k := by
  have hh := log_error_mono (by linarith [exp_one_lt_three] : exp 1 ≤ k) hkm
  have h := div_le_div_of_nonneg_left hC (by linarith : 0 < k) hkm
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add h (mul_le_mul_of_nonneg_left hh hb)

theorem uniform_blichfeldt {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    (hδ : δ ≤ 1+log π-(2+2*log 41+3*(log k+1/k))/k) : UniformTraceFloor k δ := by
  intro F _ _ hkm r hr
  let m := finrank ℚ F
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he := trace_error_mono (by exact_mod_cast hk : (3:ℝ) ≤ k) (by exact_mod_cast hkm : (k:ℝ) ≤ m)
    (C := 2+2*log 41) (by positivity) (b := 3) (by norm_num)
  have hd : (m:ℝ)*δ ≤ m*(1+log π)-(2+2*log 41+3*log (m+1:ℝ)) := by
    have hh := add_le_add hδ he
    have H : (2+2*log 41+3*log (m+1:ℝ))/m ≤ (1+log π)-δ := by linarith only [hh]
    have HH := (div_le_iff₀ hm).mp H
    linarith only [HH]
  have hF := TraceLattice.blichfeldt_discriminant_floor F r hr
  dsimp only at hF ⊢
  linarith only [hd,hF]

namespace TraceOrbit

local instance (t : K) : NumberField ℚ⟮t⟯ where
  to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) t)

/-- A uniform field estimate supplies the signature line required by every prime column. -/
theorem uniform_powered_signature {k : ℕ} {δ : ℝ} (h : UniformTraceFloor k δ) {z : K}
    (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z) (hz : z≠0)
    (hnt : ∀ n : ℕ, 0<n → z^n≠1) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) (hk : 2*k ≤ (minpoly ℤ z).natDegree)
    {n : ℕ} (hn : 0 < n) :
    let d : ℝ := (minpoly ℤ z).natDegree
    let f := 2*(exterior z).card/d
    d*(δ+log (1725/1000)-(2065/725*log (1725/1000))*f) ≤ log (powerFactor z n n) := by
  classical
  let F := ℚ⟮traceValue z⟯
  let m := finrank ℚ F
  let d := (minpoly ℤ z).natDegree
  let u := (exterior z).card
  have ht := trace_integral hi hr
  have hdim : m=(minpoly ℤ (traceValue z)).natDegree := by
    change finrank ℚ ℚ⟮traceValue z⟯ = _
    rw [adjoin.finrank (ht.tower_top (A := ℚ)),minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ht,
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
  have he : d=m*2 := hdim ▸ trace_degree hi hr hz hnt
  have he' : (d:ℝ) = (m:ℝ)*2 := by exact_mod_cast he
  have hm : 0 < (m:ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨r,hcard,hreal⟩ := real_embeddings_of_circle hr hz hnt
  have hall := card_filter_add_card_filter_not (s := conjugates z) (fun x : K => ‖(x:ℂ)‖=1)
  change (onCircle z).card + ((conjugates z).filter (fun x : K => ‖(x:ℂ)‖≠1)).card = _ at hall
  rw [off_circle_count hz hr,conjugates_card z hi] at hall
  change (onCircle z).card + 2*u = d at hall
  have hcnt : (m:ℝ) ≤ r.card+u := by exact_mod_cast (show m ≤ r.card+u by omega)
  let q := max (m:ℝ) (1725/1000*(r.card:ℝ)-340/1000*((m:ℝ)-r.card))
  have hq : max 1 (1725/1000-2065/1000*((u:ℝ)/m)) ≤ q/m := by
    apply max_le
    · exact (le_div_iff₀ hm).mpr (by simpa only [one_mul] using le_max_left (m:ℝ) _)
    · apply (le_div_iff₀ hm).mpr
      apply le_trans _ (le_max_right ..)
      field_simp
      nlinarith only [hcnt, mul_le_mul_of_nonneg_right hcnt hm.le]
  have hlog := log_le_log (zero_lt_one.trans_le (le_max_left ..)) hq
  have hg := signature_chord (show 0 ≤ (u:ℝ)/m by positivity)
  have hf := h F (by change k ≤ m; change 2*k ≤ d at hk; omega) r (fun σ hσ x => hreal σ hσ x)
  change (m:ℝ)*(δ+log (q/m)) ≤ _ at hf
  have hD := common_field_discriminant hi hr hz hnt hs hd hn
  have hpos : 0 < |(NumberField.discr F:ℝ)| := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hl := log_le_log (sq_pos_of_pos hpos) hD
  rw [log_pow] at hl
  have H := mul_le_mul_of_nonneg_left (hg.trans hlog) hm.le
  have heq : 2*(u:ℝ)/(d:ℝ) = u/m := by rw [he']; ring
  change (d:ℝ)*(δ+log (1725/1000)-2065/725*log (1725/1000)*(2*(u:ℝ)/d)) ≤ _
  rw [heq,he']
  simp only [powerFactor,ite_true,overComplex]
  change _ ≤ log ‖((minpoly ℤ (z^n)).map (Int.castRingHom ℂ)).discr‖
  simp only [Nat.cast_ofNat] at hl
  linear_combination 2*hf+2*H+hl

end TraceOrbit
end Dobrowolski
