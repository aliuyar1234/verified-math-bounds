import DiffBases.Candidate

open Real Set MeasureTheory

namespace DiffBases.Certificate

private theorem scale_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem scale_unit : decode unit=1 := by norm_num [decode,unit]
private theorem scale_mono : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem scale_strict : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
private theorem scale_min (a b : ℤ) : decode (min a b)=min (decode a) (decode b) := scale_mono.map_min

private theorem member_le_fold (ks : List Cap) (a : ℤ) {k : Cap} (hk : k ∈ ks) :
    k.upper ≤ ks.foldl (fun w c ↦ max w c.upper) a := by
  have monotone (xs : List Cap) (n : ℤ) : n ≤ xs.foldl (fun w c ↦ max w c.upper) n := by
    induction xs generalizing n with
    | nil => rfl
    | cons h t ih => exact (le_max_left _ _).trans (ih _)
  induction ks generalizing a with
  | nil => simp at hk
  | cons k' rest ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact (le_max_right _ _).trans (monotone _ _)
    · exact ih _ h

theorem peak_sound {μ : Measure ℝ} {r p : ℝ} (S : SeedState μ r p) (i : Inputs)
    (hr : 0 < r) (hr' : r=decode i.radius) (hU : p ≤ decode i.upper)
    (hK : 0 ≤ i.extraCurve) (hE : S.mass*(1-decode i.extraCurve*S.variance) ≤ decode i.extra)
    (hlocal : i.localCaps ≠ [] → ∃ q ∈ i.localCaps, 0 ≤ q.curve ∧
      S.mass*(1-decode q.curve*S.variance) ≤ decode q.upper) :
    p ≤ decode (peak i) := by
  let R := mulUp i.radius i.radius
  have hR : r^2 ≤ decode R := by rw [hr']; simpa [R,sq] using mulUp_sound i.radius i.radius
  have bound (k : ℤ) (hk : 0 ≤ k) (hcheck : mulUp k R ≤ unit) :
      p ≤ S.mass*(1-decode k*S.variance) := by
    have H := ((mul_le_mul_of_nonneg_left hR ((decoded_nonneg_iff _).mpr hk)).trans (mulUp_sound k R)).trans (scale_mono hcheck)
    rw [scale_unit] at H
    have he : r^2*S.relativeVariance=S.variance := by rw [S.relative_eq]; field_simp [hr.ne']
    have A := mul_le_mul_of_nonneg_right H S.relative_nonneg
    exact S.peak_eq.trans_le (mul_le_mul_of_nonneg_left (by nlinarith [congrArg (decode k*·) he]) S.mass_pos.le)
  let u := if mulUp i.extraCurve R ≤ unit then min i.upper i.extra else i.upper
  have hu : p ≤ decode u := by
    unfold u; split_ifs with h
    · rw [scale_min]; exact le_min hU ((bound _ hK h).trans hE)
    · exact hU
  by_cases hn : i.localCaps=[]
  · simpa [peak,hn,R,u] using hu
  by_cases h : i.localCaps.all (fun k ↦ decide (mulUp k.curve R ≤ unit))=true
  · obtain ⟨k,hk,hk0,hb⟩ := hlocal hn
    have H := (bound _ hk0 (of_decide_eq_true (List.all_eq_true.mp h _ hk))).trans hb
    have HA := H.trans (scale_mono (member_le_fold _ 0 hk))
    simpa only [peak,Id.run,List.isEmpty_eq_false_iff.mpr hn,Bool.not_false,Bool.true_and,R,u,h,↓reduceIte,scale_min]
      using le_min hu HA
  · simpa [peak,List.isEmpty_eq_false_iff.mpr hn,R,u,h] using hu

structure LeafEnclosures (i : Inputs) (b : Box) (a v : ℝ) : Prop where
  lower : decode (div b.pl (unit-b.xl)) ≤ a
  upper : a ≤ decode (if b.xh<unit then min (arc i i.radius) (divUp (min b.ph (peak i)) (unit-b.xh)) else arc i i.radius)
  variance : v ≤ decode (mulUp (mulUp i.radius i.radius) b.xh)

theorem box_enclosures {i : Inputs} {b : Box} {μ : Measure ℝ} {p : ℝ}
    (S : SeedState μ (decode i.radius) p) (hr : 0 < decode i.radius)
    (hc : b.Contains (p*unit) (S.relativeVariance*unit)) (hxl : b.xl < unit)
    (hpeak : p ≤ decode (peak i)) (harc : S.mass ≤ decode (arc i i.radius)) :
    LeafEnclosures i b S.mass S.variance := by
  have hu : (0:ℝ) < unit := by norm_num [unit]
  have hpl' : decode b.pl ≤ p := (div_le_iff₀ hu).mpr hc.pl
  have hph' : p ≤ decode b.ph := (le_div_iff₀ hu).mpr hc.ph
  have hxl' : decode b.xl ≤ S.relativeVariance := (div_le_iff₀ hu).mpr hc.xl
  have hxh' : S.relativeVariance ≤ decode b.xh := (le_div_iff₀ hu).mpr hc.xh
  have hp := S.peak_eq
  have he : (decode i.radius)^2*S.relativeVariance=S.variance := by rw [S.relative_eq]; field_simp [hr.ne']
  have hs : (decode i.radius)^2 ≤ decode (mulUp i.radius i.radius) := by simpa [sq] using mulUp_sound i.radius i.radius
  constructor
  · apply (div_sound _ _ (by omega)).trans
    rw [scale_sub,scale_unit]
    have hpos := scale_strict hxl
    rw [scale_unit] at hpos
    apply (div_le_iff₀ (sub_pos.mpr hpos)).mpr
    linarith [mul_le_mul_of_nonneg_left hxl' S.mass_pos.le]
  · split_ifs with h
    · rw [scale_min]
      apply le_min harc
      apply le_trans _ (divUp_sound _ _ (by omega))
      rw [scale_sub,scale_unit,scale_min]
      have hden := scale_strict h
      rw [scale_unit] at hden
      apply (le_div_iff₀ (sub_pos.mpr hden)).mpr
      linarith [le_min hph' hpeak,mul_le_mul_of_nonneg_left hxh' S.mass_pos.le]
    · exact harc
  · rw [← he]
    exact (mul_le_mul hs hxh' S.relative_nonneg ((sq_nonneg _).trans hs)).trans (mulUp_sound _ _)

end DiffBases.Certificate
