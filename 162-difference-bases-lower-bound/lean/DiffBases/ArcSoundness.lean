import DiffBases.ReplaySoundness

namespace DiffBases.Certificate

private theorem fixed_order {a b : ℤ} (h : a ≤ b) : decode a ≤ decode b := by
  unfold decode unit
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem fixed_min (a b : ℤ) : decode (min a b) = min (decode a) (decode b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (fixed_order h)]
  · rw [min_eq_right h,min_eq_right (fixed_order h)]

private theorem decoded_unit : decode unit = 1 := by norm_num [decode,unit]

private theorem fixed_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ decode z := by
  unfold decode unit; positivity

private theorem cap_from_list (ks : List Cap) (v start : ℤ) (k : Cap) (hk : k ∈ ks) :
    massCap k.upper k.curve v ≤ ks.foldl (fun w c ↦ max w (massCap c.upper c.curve v)) start := by
  have monotone (xs : List Cap) (a : ℤ) : a ≤ xs.foldl (fun w c ↦ max w (massCap c.upper c.curve v)) a := by
    induction xs generalizing a with
    | nil => rfl
    | cons h t ih => exact (le_max_left _ _).trans (ih _)
  induction ks generalizing start with
  | nil => simp at hk
  | cons h t ih =>
    rcases List.mem_cons.mp hk with rfl | hm
    · exact (le_max_right _ _).trans (monotone _ _)
    · exact ih _ hm

/-- Each physical arc needs one applicable support-position kernel. The replay
takes the largest local bound because the position is unknown to the box. -/
theorem arc_sound (i : Inputs) (s : ℤ) {a w : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hglobal : 2*s < 398*unit/1000 →
      0 ≤ moment i s ∧ 2*a^2*w ≤ decode (moment i s) ∧
      0 ≤ i.curvature ∧ a*(1-decode i.curvature*w) ≤ decode i.upper ∧
      0 ≤ i.extraCurve ∧ a*(1-decode i.extraCurve*w) ≤ decode i.extra)
    (hloc : 2*s < 398*unit/1000 → s ≤ 15*unit/100 → i.localCaps ≠ [] →
      ∃ k ∈ i.localCaps, 0 ≤ k.curve ∧ a*(1-decode k.curve*w) ≤ decode k.upper) :
    a ≤ decode (arc i s) := by
  by_cases h : 2*s ≥ 398*unit/1000
  · simpa [arc,h,decoded_unit] using ha1
  have hh := lt_of_not_ge h
  obtain ⟨hv,hm,hk,hc,he,hce⟩ := hglobal hh
  have A := massCap_sound i.upper i.curvature (moment i s) hk hv ha hc hm
  have B := massCap_sound i.extra i.extraCurve (moment i s) he hv ha hce hm
  have hbase := le_min ha1 (le_min A B)
  by_cases hr : s > 15*unit/100
  · simpa [arc,h,hr,fixed_min,decoded_unit] using hbase
  by_cases hnil : i.localCaps = []
  · simpa [arc,h,hnil,fixed_min,decoded_unit] using hbase
  obtain ⟨k,hin,hk',hU⟩ := hloc hh (le_of_not_gt hr) hnil
  have localMax := (massCap_sound k.upper k.curve _ hk' hv ha hU hm).trans
    (fixed_order (cap_from_list i.localCaps (moment i s) 0 k hin))
  simpa [arc,h,hr,List.isEmpty_eq_false_iff.mpr hnil,fixed_min,decoded_unit,and_assoc] using le_min hbase localMax

/-- Subtracting the seed's mandatory contribution from an overlap majorant
allows outward rounding in opposite directions for mass and variance. -/
theorem overlapBound_sound (k : Overlap) (a v : ℤ) {A V J : ℝ} (ha : 0 ≤ a)
    (hA : decode a ≤ A) (hV : V ≤ decode v) (hk : 0 ≤ k.curve)
    (hc : J ≤ decode k.upper - A * max 0 (decode k.atZero - decode k.curve*V)) :
    J ≤ decode (overlapBound k a v) := by
  have hcv := (mul_le_mul_of_nonneg_left hV (fixed_nonneg hk)).trans (mulUp_sound k.curve v)
  have he (m n : ℤ) : decode (m-n) = decode m-decode n := by unfold decode; push_cast; ring
  have h0 : decode 0 = 0 := by norm_num [decode]
  have hmax (z : ℤ) : decode (max 0 z) = max 0 (decode z) := by
    rcases le_total 0 z with h | h
    · simp [max_eq_right h,max_eq_right (fixed_nonneg h)]
    · have hh := fixed_order h
      rw [h0] at hh
      simp [max_eq_left h,max_eq_left hh,h0]
  let q := max 0 (k.atZero-mulUp k.curve v)
  have hq : decode q ≤ max 0 (decode k.atZero-decode k.curve*V) := by
    rw [show decode q = _ from hmax _,he]
    exact max_le_max_left _ (sub_le_sub_left hcv _)
  have hq0 := fixed_nonneg (le_max_left 0 (k.atZero-mulUp k.curve v))
  have hl := (mul_sound a q).trans (mul_le_mul hA hq hq0 ((fixed_nonneg ha).trans hA))
  have hr := fixed_order (le_max_right 0 (k.upper-mul a q))
  rw [he] at hr
  change J ≤ decode (max 0 (k.upper-mul a q))
  linarith

end DiffBases.Certificate
