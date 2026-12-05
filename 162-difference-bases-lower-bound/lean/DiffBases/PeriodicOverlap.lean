import DiffBases.PeriodicModeData
import DiffBases.KernelSpectral
import DiffBases.PeakInputs
import DiffBases.PrunedArc

open Real MeasureTheory Set

namespace DiffBases.Certificate

open DiffBases.KernelGrid DiffBases.KernelGrid.Data

private def theta : ℚ := 4493409457909/1000000000000
private def firstRoot : ℚ := 2522740145808125042611/1000000000000000000000000
private def bound (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => ((j:ℚ)+1)/50*firstRoot
  | k+2 => lookup periodicBudget ((k+2:ℕ)*theta)

private theorem modes_present : ∀ k : Fin 11, present periodicBudget ((k.val+2:ℕ)*theta) = true := by decide +kernel

private theorem mode_bounds {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 50) (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000))
    (k : ℕ) (hk : k ≤ 12) : spectralModulus (densityLaw f) ((k:ℝ)*trialFrequency) ≤ (bound j k:ℝ) := by
  rw [density_spectralModulus hf hnn]
  match k with
  | 0 => simp [amplitude,bound,hi]
  | 1 =>
    have hroot : sqrt (795527230409/125000000000000000) ≤ (firstRoot:ℝ) := Real.sqrt_le_iff.mpr (by norm_num [firstRoot])
    simpa [bound] using hz.trans (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (j.val+1:ℝ)/50))
  | k+2 =>
    let i : Fin 11 := ⟨k,by omega⟩
    let w : ℚ := (k+2:ℕ)*theta
    have H := lookup_sound periodicBudget w (4000000/9737931) (by norm_num) periodicBudget_sound (modes_present i)
    have hw : (w:ℝ) = ((k+2:ℕ):ℝ)*trialFrequency := by simp [w,theta,trialFrequency]
    have he := fourier_budget hint hi (4000000/9737931) H.1
    have hd : 0 ≤ ∫ t, (1-cos ((w:ℝ)*t))*excess f (4000000/9737931) t := integral_nonneg_of_ae
      ((excess_nonneg hnn hfloor).mono fun _ ht ↦ mul_nonneg (sub_nonneg.mpr (cos_le_one _)) ht)
    change amplitude f _ ≤ (lookup periodicBudget w:ℝ)
    rw [← hw,amplitude,Real.sqrt_le_iff]
    refine ⟨H.2.1.le,?_⟩
    have hcap := H.2.2
    push_cast at hcap
    linarith

private def upper (j : ℕ) (k : ℕ) : List ℤ → ℚ
  | [] => 0
  | a::as => |(a:ℚ)| * bound j k+upper j (k+1) as

private def curve (k : ℕ) : List ℤ → ℚ
  | [] => 0
  | a::as => max 0 (a:ℚ)*((k:ℚ)*theta)^2/2 + curve (k+1) as

private def ordinary := [Poly.overlap1,Poly.overlap2,Poly.overlap3]
private def fits (j : ℕ) (q : Poly.Coeffs) (p : Overlap) : Bool :=
  decide (upper j 0 q/1000000 ≤ (p.upper:ℚ)/100000000000000 ∧
    (p.atZero:ℚ)/100000000000000 ≤ (q.sum:ℚ)/1000000 ∧ curve 0 q/1000000 ≤ (p.curve:ℚ)/100000000000000)

set_option maxHeartbeats 0 in
private theorem ordinary_checks : (lineBranches.zipIdx.all fun (b,j) ↦
    (ordinary.zip (b.1.overlap.take 3)).all fun (q,p) ↦ fits j q p) = true := by decide +kernel

private theorem linear_lower (q : Poly.Coeffs) (k : ℕ) (x : ℝ) :
    (q.sum:ℝ)-(curve k q:ℝ)*x^2 ≤ Poly.cosineSum (trialFrequency*x) k q := by
  induction q generalizing k with
  | nil => simp [curve,Poly.cosineSum]
  | cons a as ih =>
    have H := ih (k+1)
    have htheta : (theta:ℝ) = trialFrequency := by norm_num [theta,trialFrequency]
    simp only [curve,List.sum_cons,Int.cast_add,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_max,
      Rat.cast_pow,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_zero,Rat.cast_ofNat,htheta,Poly.cosineSum]
    by_cases h : 0 ≤ (a:ℝ)
    · rw [max_eq_right h]
      linarith [mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=(k:ℝ)*(trialFrequency*x))) h]
    · rw [max_eq_left (le_of_not_ge h)]
      linarith [mul_le_mul_of_nonpos_left (cos_le_one ((k:ℝ)*(trialFrequency*x))) (le_of_not_ge h)]

private theorem translated_upper (j : Fin 50) (q : Poly.Coeffs) (k : ℕ) (c : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmode : ∀ i, k ≤ i → i < k+q.length → spectralModulus μ (i*trialFrequency) ≤ (bound j i:ℝ)) :
    Integrable (fun x ↦ Poly.cosineSum (trialFrequency*(c-x)) k q) μ ∧
    (∫ x, Poly.cosineSum (trialFrequency*(c-x)) k q ∂μ) ≤ (upper j k q:ℝ) := by
  induction q generalizing k with
  | nil => simp [Poly.cosineSum,upper]
  | cons a as ih =>
    obtain ⟨hint,H⟩ := ih (k+1) (fun i hl hr ↦ hmode i (by omega) (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hr))
    let v : KernelTerm := ⟨(k:ℚ)*theta,a,0,|(a:ℚ)|⟩
    have hv : v.valid = true := by simp [v,KernelTerm.valid,sq_abs]
    have hθ : (v.frequency:ℝ) = k*trialFrequency := by simp [v,theta,trialFrequency]
    have intV := v.integrable_value μ (g:=fun x : ℝ ↦ -1*(x-c)) (by fun_prop)
    have ht := v.translated_bound hv μ c (-1) (Or.inr rfl)
    have he (x : ℝ) : v.value (-1*(x-c)) = (a:ℝ)*cos (k*(trialFrequency*(c-x))) := by
      unfold KernelTerm.value
      rw [hθ,show (k:ℝ)*trialFrequency*(-1*(x-c)) = k*(trialFrequency*(c-x)) by ring]
      simp [v]
    simp_rw [he] at intV ht
    rw [hθ] at ht
    have hm := mul_le_mul_of_nonneg_left (hmode k le_rfl (by simp)) (abs_nonneg (a:ℝ))
    have harea : (v.amplitudeBound:ℝ) = |(a:ℝ)| := by simp [v]
    rw [harea] at ht
    simp only [Poly.cosineSum,upper,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,Rat.cast_intCast]
    exact ⟨intV.add hint,by rw [integral_add intV hint]; exact add_le_add (ht.trans hm) H⟩

private theorem cosine_band {z : ℝ} (hl : 383/1000 ≤ |z|) (hr : |z| ≤ shortPeriod/2) :
    cos (trialFrequency*z) ≤ -7/50 := by
  have hp := trialFrequency_pos
  have he : trialFrequency*shortPeriod = 2*π := by unfold shortPeriod; field_simp [hp.ne']
  have ht : trialFrequency*|z| ≤ π := by linarith [mul_le_mul_of_nonneg_left hr hp.le]
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ trialFrequency*(383/1000)) ht
    (mul_le_mul_of_nonneg_left hl hp.le)
  rw [←abs_of_pos hp,←abs_mul,cos_abs,abs_of_pos hp] at h
  have hh := Trig.cos_upper_eight (trialFrequency*(383/1000))
  exact h.trans (hh.trans (by norm_num [trialFrequency]))

private theorem period_recenter (q : Poly.Coeffs) (k : ℕ) (c x : ℝ) :
    Poly.cosineSum (trialFrequency*(c-x)) k q =
      Poly.cosineSum (trialFrequency*centeredCoordinate shortPeriod c x) k q := by
  induction q generalizing k with
  | nil => rfl
  | cons a as ih =>
    rw [Poly.cosineSum,Poly.cosineSum,ih]
    let n := round (shortPeriod⁻¹*(x-c))
    have hθ : trialFrequency*shortPeriod = 2*π := by unfold shortPeriod; field_simp [trialFrequency_pos.ne']
    have h1 : (k:ℝ)*(trialFrequency*centeredCoordinate shortPeriod c x) =
        k*(trialFrequency*(x-c))-((k:ℤ)*n:ℤ)*(2*π) := by
      change (k:ℝ)*(trialFrequency*(x-c-(n:ℝ)*shortPeriod)) = _
      push_cast
      linear_combination -(k:ℝ)*(n:ℝ)*hθ
    rw [h1,cos_sub_int_mul_two_pi,show (k:ℝ)*(trialFrequency*(c-x)) = -(k*(trialFrequency*(x-c))) by ring,cos_neg]

/-- For any of the first three overlap records, the ordinary circle polynomial
pays for the distant set and the quadratic part of the disjoint central seed. -/
theorem periodic_overlap_integral {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 50) (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000))
    (p : Overlap) (hp : p ∈ (lineEntry j).1.overlap.take 3)
    (c : ℝ) {r ρ : ℝ} (hr : r ≤ 15/100) (hρ : ρ ≤ 15/1000) :
    let T := centeredCoordinate shortPeriod c
    let B := centeredArc shortPeriod c r
    let J := {x : ℝ | shortPeriod-1-ρ ≤ |T x|}
    (densityLaw f).real J + ∫ x in B, max 0 (decode p.atZero-decode p.curve*(T x)^2) ∂densityLaw f ≤ decode p.upper := by
  let L := shortPeriod
  let T := centeredCoordinate L c
  let B := centeredArc L c r
  let J := {x : ℝ | L-1-ρ ≤ |T x|}
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have H := List.all_eq_true.mp ordinary_checks _ (List.getElem_mem (l:=lineBranches.zipIdx) (n:=j.val)
    (by simpa only [List.length_zipIdx,line_metadata.1] using j.isLt))
  simp only [List.getElem_zipIdx,Nat.zero_add,List.all_eq_true] at H
  obtain ⟨index,hidx,eqp⟩ := List.getElem_of_mem hp
  have hidx' : index < 3 := by have hh := hidx; rw [List.length_take] at hh; omega
  let q := ordinary[index]'(by exact hidx')
  have hzipped : (q,p) ∈ ordinary.zip ((lineEntry j).1.overlap.take 3) := by
    have I : index < (ordinary.zip ((lineEntry j).1.overlap.take 3)).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hidx',hidx⟩
    have hm := List.getElem_mem (l:=ordinary.zip ((lineEntry j).1.overlap.take 3)) (n:=index) I
    rw [← eqp]
    rw [List.getElem_zip] at hm
    exact hm
  have hfit := H (q,p) hzipped
  simp only [fits,decide_eq_true_eq] at hfit
  have hc : (curve 0 q:ℝ)/1000000 ≤ decode p.curve := by unfold decode unit; exact_mod_cast hfit.2.2
  have hz0 : decode p.atZero ≤ (q.sum:ℝ)/1000000 := by unfold decode unit; exact_mod_cast hfit.2.1
  have hU : (upper j 0 q:ℝ)/1000000 ≤ decode p.upper := by unfold decode unit; exact_mod_cast hfit.1
  have hq := (List.of_mem_zip hzipped).1
  have props : q.length ≤ 13 ∧ 0 ≤ curve 0 q ∧ (∀ t, 0 ≤ Poly.cosineSum t 0 q) ∧
      (∀ t, cos t ≤ -7/50 → 1000000 ≤ Poly.cosineSum t 0 q) := by
    simp only [ordinary,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    · rw [h]; exact ⟨by decide,by decide +kernel,Poly.overlap1_nonneg,Poly.overlap1_majorizes⟩
    · rw [h]; exact ⟨by decide,by decide +kernel,Poly.overlap2_nonneg,Poly.overlap2_majorizes⟩
    · rw [h]; exact ⟨by decide,by decide +kernel,Poly.overlap3_nonneg,Poly.overlap3_majorizes⟩
  have U := translated_upper j q 0 c μ (fun k _ hk ↦ mode_bounds hf hint hnn hi hfloor j hz k (by omega))
  let Q (x : ℝ) := Poly.cosineSum (trialFrequency*(c-x)) 0 q/1000000
  let K := decode p.curve
  let credit (x : ℝ) := max 0 (decode p.atZero-K*(T x)^2)
  have hK0 : (0:ℝ) ≤ (curve 0 q:ℝ) := by exact_mod_cast props.2.1
  have hK : 0 ≤ K := (div_nonneg hK0 (by norm_num)).trans hc
  have hT := centeredCoordinate_measurable L c
  have hJ : MeasurableSet J := measurableSet_le measurable_const hT.norm
  have hB := centeredArc_measurable L c r
  have hI : Integrable credit μ := by
    refine (integrable_const (max 0 (decode p.atZero))).mono' (by dsimp [credit]; fun_prop (disch:=exact hT)) ?_
    filter_upwards with x
    simp only [credit,Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) _)]
    exact max_le_max_left _ (sub_le_self _ (mul_nonneg hK (sq_nonneg _)))
  have hL : 1398/1000 < L := by dsimp [L,shortPeriod]; linarith [trialPeriod.1]
  have hQ (x : ℝ) : Q x = Poly.cosineSum (trialFrequency*T x) 0 q/1000000 := by simp [Q,period_recenter q 0 c x,L,T]
  have Hdom (x : ℝ) : J.indicator (fun _ ↦ (1:ℝ)) x + B.indicator credit x ≤ Q x := by
    have Hpos : 0 ≤ Q x := div_nonneg (props.2.2.1 _) (by norm_num)
    by_cases hj : x ∈ J
    · have hJ' : L-1-ρ ≤ |T x| := hj
      have hb : x ∉ B := fun h ↦ by change |T x| ≤ r at h; linarith
      have H' := props.2.2.2 _ (cosine_band (by linarith : 383/1000 ≤ |T x|) (centeredCoordinate_abs (by linarith : 0<L) c x))
      simp only [indicator_of_mem hj,indicator_of_notMem hb,add_zero,hQ]
      linarith
    · by_cases hb : x ∈ B
      · simp only [indicator_of_notMem hj,indicator_of_mem hb,zero_add,credit]
        apply max_le Hpos
        rw [hQ]
        linarith [linear_lower q 0 (T x),mul_le_mul_of_nonneg_right hc (sq_nonneg (T x))]
      · simpa only [indicator_of_notMem hb,indicator_of_notMem hj,add_zero] using Hpos
  have M := integral_mono (((integrable_const (1:ℝ)).indicator hJ).add (hI.indicator hB)) (U.1.div_const (1000000:ℝ)) Hdom
  simp only [Pi.add_apply] at M
  rw [integral_add ((integrable_const _).indicator hJ) (hI.indicator hB),integral_indicator hJ,
    integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one,integral_div] at M
  exact M.trans ((div_le_div_of_nonneg_right U.2 (by norm_num)).trans hU)

end DiffBases.Certificate
