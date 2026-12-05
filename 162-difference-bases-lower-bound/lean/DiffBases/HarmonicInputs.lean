import DiffBases.TrigEnclosures
import DiffBases.InputSoundness
import DiffBases.DensityMeasure
import DiffBases.Harmonics
import DiffBases.Kernels

namespace DiffBases.Certificate

open MeasureTheory Real Set

private def harmonicFreq (k : ℕ) : ℚ := k*(4493409457909/1000000000000 : ℚ)
private def turns (k : ℕ) := (7*k+5)/10
private def scaledEntry (entries : List ℤ) (j : ℕ) : ℚ :=
  ((entries[j]?.getD 0 : ℤ) : ℚ)/100000000000000000

private def sincEntries : List ℤ := [4719044922582490, 5874273940074546, -4273657222955327, -2039153061206409, 3587392511910247, 120591115981285, -2736388163828341, 962981183610728, 1812565117515757, -1503802962676339, -911563879485184, 1638028344825066, 120504335848653, -1468489407819363, 492693609977008, 1094258427150131, -886957140159575, -614001275108446]
private def lineModes : List ℤ := [46608862881068208, 47616085511336180, 37863027696731741, 40214176983289267, 45600630336601487, 42362830870892054, 39495570544446024, 43171915516797016, 43972834078530020, 40757338401745999, 41349907328415505, 43809490088452802, 42362746725746620, 40792912952822231, 42722110975538783, 43296640810450059, 41374344138658659, 41644453282590881]
private def diameterModes : List ℤ := [46616355097553700, 47623330358691613, 37873120435112811, 40223476172352598, 45608379123416222, 42371471678345990, 39505103577956992, 43180322914319481, 43981017570772782, 40766465558332043, 41358851230951099, 43817718686926279, 42371387557867104, 40802028979357780, 42730647213407713, 43305012882203618, 41383280580424971, 41653307755548061]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sine_checks : ∀ j : Fin 18,
    Trig.sineUpper 35 (turns (j.val+2)) (harmonicFreq (j.val+2)) ≤
      harmonicFreq (j.val+2)*scaledEntry sincEntries j := by decide +kernel

theorem harmonic_sinc_upper (j : Fin 18) :
    sin ((j.val+2:ℝ)*trialFrequency)/((j.val+2:ℝ)*trialFrequency) ≤
      (scaledEntry sincEntries j : ℝ) := by
  let q := harmonicFreq (j.val+2)
  have he : (q:ℝ) = (j.val+2:ℝ)*trialFrequency := by simp [q,harmonicFreq,trialFrequency]
  have h := Trig.sineUpper_sound 35 (turns (j.val+2)) q
  have hc : (Trig.sineUpper 35 (turns (j.val+2)) q : ℝ) ≤
      (q:ℝ)*(scaledEntry sincEntries j : ℝ) := by exact_mod_cast sine_checks j
  rw [← he]
  apply (div_le_iff₀ (by rw [he]; exact mul_pos (by positivity) trialFrequency_pos)).mpr
  rw [mul_comm]
  exact h.trans hc

private def modeCheck (m : ℚ) (u : List ℤ) (j : Fin 18) : Prop :=
  0 ≤ scaledEntry u j ∧ 1-2*m+2*m*scaledEntry sincEntries j ≤ (scaledEntry u j)^2

private theorem line_mode_checks (j : Fin 18) : modeCheck (4000000/9737931) lineModes j := by
  revert j
  unfold modeCheck
  decide +kernel

private theorem diameter_mode_checks (j : Fin 18) : modeCheck (10000/24347) diameterModes j := by
  revert j
  unfold modeCheck
  decide +kernel

private theorem amplitude_bound {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m : ℚ} (hm : 0 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), (m:ℝ) ≤ correlation f t)
    {entries : List ℤ} (j : Fin 18) (hu : modeCheck m entries j) :
    amplitude f ((j.val+2:ℝ)*trialFrequency) ≤ (scaledEntry entries j : ℝ) := by
  let w := (j.val+2:ℝ)*trialFrequency
  have hw : 0 < w := mul_pos (by positivity) trialFrequency_pos
  have hid := fourier_budget hf hi (m:ℝ) hw
  have hd : 0 ≤ ∫ t, (1-cos (w*t))*excess f m t := by
    apply integral_nonneg_of_ae
    filter_upwards [excess_nonneg hnn hfloor] with t ht
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one _)) ht
  have hs : sin w / w ≤ (scaledEntry sincEntries j : ℝ) := harmonic_sinc_upper j
  have hmr : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hu0 : 0 ≤ (scaledEntry entries j : ℝ) := by exact_mod_cast hu.1
  have hu2 : 1-2*(m:ℝ)+2*m*(scaledEntry sincEntries j:ℝ) ≤ (scaledEntry entries j:ℝ)^2 := by
    exact_mod_cast hu.2
  unfold amplitude
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hu0,?_⟩
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(m:ℝ))]

private def scale : ℤ := 100000000000000000
private def modeNum (entries : List ℤ) (root : ℤ) (j : Fin 50) : ℕ → ℤ
  | 0 => 50*scale
  | 1 => (j.val+1:ℤ)*root
  | k+2 => 50*(entries[k]?.getD 0)

noncomputable def modeCap (entries : List ℤ) (root : ℤ) (j : Fin 50) (k : ℕ) : ℝ :=
  (modeNum entries root j k : ℝ)/(50*scale)

private theorem modes_sound {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m : ℚ} (hm : 0 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), (m:ℝ) ≤ correlation f t)
    {entries : List ℤ} (hc : ∀ j : Fin 18, modeCheck m entries j) (root : ℤ) (j : Fin 50)
    (hone : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*(root:ℝ)/scale)
    (k : ℕ) (hk : k < 20) : amplitude f (k*trialFrequency) ≤ modeCap entries root j k := by
  match k with
  | 0 => norm_num [amplitude,hi,modeCap,modeNum,scale]
  | 1 =>
    simp only [Nat.cast_one,one_mul]
    convert hone using 1
    unfold modeCap modeNum
    push_cast
    ring
  | k+2 =>
    let z : Fin 18 := ⟨k,by omega⟩
    have h := amplitude_bound hf hnn hi hm hfloor z (hc z)
    convert h using 1
    · simp [z]
    · simp [modeCap,modeNum,scaledEntry,scale,z]
      ring

private def dot (u : ℕ → ℤ) (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::as => a*u k + dot u (k+1) as

private def capCheck (entries : List ℤ) (root : ℤ) (j : ℕ) (i : Inputs) : Bool :=
  if hj : j < 50 then
    let u := modeNum entries root ⟨j,hj⟩
    decide (dot u 0 quintic * unit ≤ i.upper * (50*scale*quintic.sum)) &&
    decide (dot u 0 Poly.r3 * unit ≤ i.extra * (50*scale*Poly.r3.sum))
  else false

set_option maxHeartbeats 0 in
private theorem line_cap_checks :
    (lineBranches.zipIdx.all fun ⟨c,j⟩ ↦ capCheck lineModes 252274014580813 j c.1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem diameter_cap_checks :
    (diameterBranches.zipIdx.all fun ⟨c,j⟩ ↦ capCheck diameterModes 977723662398697 j c.1) = true := by
  decide +kernel

private theorem cos_int (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ cos (w*(c-x))) μ := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun x ↦ abs_cos_le_one _

private theorem sum_int (μ : Measure ℝ) [IsFiniteMeasure μ] (w c : ℝ) (k : ℕ) (as : List ℤ) :
    Integrable (fun x : ℝ ↦ Poly.cosineSum (w*(c-x)) k as) μ := by
  induction as generalizing k with
  | nil => simp [Poly.cosineSum]
  | cons a as ih =>
    simp only [Poly.cosineSum,← mul_assoc]
    exact ((cos_int μ (k*w) c).const_mul a).add (ih _)

private theorem cap_sum (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℕ → ℤ) (w c : ℝ)
    (k : ℕ) (as : List ℤ) (hnn : ∀ a ∈ as, 0 ≤ a)
    (hc : ∀ j, k ≤ j → j < k+as.length → (∫ x, cos ((j:ℝ)*w*(c-x)) ∂μ) ≤
      (u j:ℝ)/(50*scale)) :
    (∫ x, Poly.cosineSum (w*(c-x)) k as ∂μ) ≤ (dot u k as : ℝ)/(50*scale) := by
  induction as generalizing k with
  | nil => simp [Poly.cosineSum,dot]
  | cons a as ih =>
    have h1 := hc k le_rfl (by simp)
    have h2 := ih (k+1) (fun b hb ↦ hnn b (List.mem_cons_of_mem _ hb))
      (fun j hj hj' ↦ hc j (by omega) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hj'))
    simp only [Poly.cosineSum,← mul_assoc]
    rw [integral_add ((cos_int μ (k*w) c).const_mul _) (sum_int μ w c (k+1) as),integral_const_mul]
    unfold dot
    push_cast
    have hmul := mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hnn a List.mem_cons_self : 0 ≤ (a:ℝ))
    simpa only [add_div, mul_div_assoc] using add_le_add hmul h2

/-- Uniform translated bounds for the two normalized trigonometric polynomials. -/
def FourierCaps (μ : Measure ℝ) (i : Inputs) : Prop :=
  ∀ c : ℝ,
    (∫ x, Poly.cosineSum (trialFrequency*(c-x)) 0 quintic ∂μ) ≤
        (quintic.sum:ℝ)*decode i.upper ∧
    (∫ x, Poly.cosineSum (trialFrequency*(c-x)) 0 Poly.r3 ∂μ) ≤
        (Poly.r3.sum:ℝ)*decode i.extra

private theorem density_integral {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (g : ℝ → ℝ) : (∫ x, g x ∂densityLaw f) = ∫ x, f x*g x := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (by filter_upwards with x; finiteness)]
  simp [ENNReal.toReal_ofReal (hnn _),smul_eq_mul]

private theorem caps_at {bs : List (Inputs × Tree)} {entries : List ℤ} {root : ℤ}
    (h : (bs.zipIdx.all fun ⟨c,j⟩ ↦ capCheck entries root j c.1) = true)
    (j : Fin 50) (hj : j.val < bs.length) : capCheck entries root j.val bs[j.val].1 = true := by
  have H := List.all_eq_true.mp h _ (List.getElem_mem (l:=bs.zipIdx) (n:=j.val) (by simpa using hj))
  simpa using H

private theorem harmonic_caps {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {entries : List ℤ} {root : ℤ}
    {j : Fin 50} {i : Inputs} (hcheck : capCheck entries root j.val i = true)
    (hmode : ∀ k : ℕ, k < 20 → amplitude f (k*trialFrequency) ≤ modeCap entries root j k) :
    FourierCaps (densityLaw f) i := by
  let μ := densityLaw f
  let u := modeNum entries root j
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  intro c
  have ht (k : ℕ) (hk : k < 20) :
      (∫ x, cos ((k:ℝ)*trialFrequency*(c-x)) ∂μ) ≤ (u k:ℝ)/(50*scale) := by
    have H := translated_cos_le (μ:=μ) (k*trialFrequency) c
    dsimp only [μ] at H
    rw [density_integral hf hnn (fun x ↦ cos ((k:ℝ)*trialFrequency*x)),
      density_integral hf hnn (fun x ↦ sin ((k:ℝ)*trialFrequency*x))] at H
    exact H.trans (hmode k hk)
  simp only [capCheck,j.isLt,↓reduceDIte,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have bound (as : List ℤ) (nn : ∀ a ∈ as, 0 ≤ a) (len : as.length ≤ 20)
      (b : ℤ) (h : dot u 0 as * unit ≤ b * (50*scale*as.sum)) :
      (∫ x, Poly.cosineSum (trialFrequency*(c-x)) 0 as ∂μ) ≤ (as.sum:ℝ)*decode b := by
    have H := cap_sum μ u trialFrequency c 0 as nn (fun k _ hk ↦ ht k (by omega))
    apply H.trans
    have hc : (dot u 0 as:ℝ)*unit ≤ (b:ℝ)*(50*scale*(as.sum:ℝ)) := by exact_mod_cast h
    norm_num [scale,unit,decode] at hc ⊢
    linarith
  constructor
  · exact bound quintic (by decide) (by decide) i.upper hcheck.1
  · exact bound Poly.r3 (by decide) (by decide) i.extra hcheck.2

theorem line_fourier_caps {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 50) (hangle : amplitude f trialFrequency ≤
      ((j.val+1:ℝ)/50)*sqrt (795527230409/125000000000000000)) :
    FourierCaps (densityLaw f) (lineEntry j).1 := by
  apply harmonic_caps hf hint hnn hi (caps_at line_cap_checks j (line_metadata.1.symm ▸ j.isLt))
  apply modes_sound hint hnn hi (m:=4000000/9737931) (by norm_num) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hfloor)
    line_mode_checks
  have hroot : sqrt (795527230409/125000000000000000) ≤ (252274014580813:ℝ)/scale :=
    Real.sqrt_le_iff.mpr (by norm_num [scale])
  have H := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (j.val+1:ℝ)/50)
  push_cast
  simpa only [mul_div_assoc] using hangle.trans H

theorem diameter_fourier_caps {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f t)
    (j : Fin 50) (hangle : amplitude f trialFrequency ≤
      ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000)) :
    FourierCaps (densityLaw f) (diameterEntry j).1 := by
  apply harmonic_caps hf hint hnn hi (caps_at diameter_cap_checks j (diameter_metadata.1.symm ▸ j.isLt))
  apply modes_sound hint hnn hi (m:=10000/24347) (by norm_num) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hfloor)
    diameter_mode_checks
  have hroot : sqrt (11949294500179/125000000000000000) ≤ (977723662398697:ℝ)/scale :=
    Real.sqrt_le_iff.mpr (by norm_num [scale])
  have H := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (j.val+1:ℝ)/50)
  push_cast
  simpa only [mul_div_assoc] using hangle.trans H

end DiffBases.Certificate
