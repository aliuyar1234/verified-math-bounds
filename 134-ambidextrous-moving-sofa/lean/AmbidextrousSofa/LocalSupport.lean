import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AmbidextrousSofa.Ordered
open Set

/-- A positive interior maximum cannot occur if the midpoint is bounded by the
mean of its two neighbours on every sufficiently short symmetric interval. -/
theorem midpoint_maximum {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hmid : ∀ x ∈ Ioo a b, ∃ d > 0, ∀ h, 0 < h → h < d → 2*f x ≤ f (x-h)+f (x+h))
    (ha : f a ≤ 0) (hb : f b ≤ 0) : ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro x hx
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hf
  have bound := isMaxOn_iff.mp hmax
  have hmpos : 0 < f m := hpos.trans_le (bound x hx)
  let peaks := Icc a b ∩ f ⁻¹' {f m}
  have hc : IsCompact peaks := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨p,hp⟩ := hc.exists_isLeast ⟨m,hm,rfl⟩
  have hval : f p = f m := hp.1.2
  have hab : p ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hp.1.1.1 ?_,lt_of_le_of_ne hp.1.1.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  obtain ⟨d,hd,hlocal⟩ := hmid p hab
  let e := min d (min (p-a) (b-p))/2
  have epos : 0 < e := by
    dsimp [e]
    exact half_pos (lt_min hd (lt_min (sub_pos.mpr hab.1) (sub_pos.mpr hab.2)))
  have ed : e < d := by
    have := min_le_left d (min (p-a) (b-p))
    dsimp [e] at *
    linarith
  have epa : e ≤ p-a := by
    have := (min_le_right d (min (p-a) (b-p))).trans (min_le_left ..)
    dsimp [e] at *
    linarith
  have ebp : e ≤ b-p := by
    have := (min_le_right d (min (p-a) (b-p))).trans (min_le_right ..)
    dsimp [e] at *
    linarith
  have hminus : p-e ∈ Icc a b := ⟨by linarith, by linarith [hab.2]⟩
  have hplus : p+e ∈ Icc a b := ⟨by linarith [hab.1], by linarith⟩
  have hpeak : p-e ∈ peaks := ⟨hminus, by
    change f (p-e) = f m
    linarith only [hval, hlocal e epos ed, bound _ hminus, bound _ hplus]⟩
  linarith only [hp.2 hpeak, epos]

/-- Local affine lower supports imply the chord inequality, even where an
optimising partition changes discontinuously. -/
theorem chord_of_local_support {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hs : ∀ x ∈ Ioo a b, ∃ k d : ℝ, 0 < d ∧ ∀ y, |y-x| < d → f x+k*(y-x) ≤ f y)
    (x : ℝ) (hx : x ∈ Icc a b) :
    (b-a)*f x ≤ (b-x)*f a+(x-a)*f b := by
  let F := fun t => (b-a)*f t-((b-t)*f a+(t-a)*f b)
  have hc : ContinuousOn F (Icc a b) := by dsimp [F]; fun_prop
  have hmid (p : ℝ) (hp : p ∈ Ioo a b) :
      ∃ d > 0, ∀ h, 0 < h → h < d → 2*F p ≤ F (p-h)+F (p+h) := by
    obtain ⟨k,d,hd,hs'⟩ := hs p hp
    refine ⟨d,hd,?_⟩
    intro h hpos hh
    have h₁ := hs' (p-h) (by rwa [show p-h-p = -h by ring, abs_neg, abs_of_pos hpos])
    have h₂ := hs' (p+h) (by simpa [abs_of_pos hpos] using hh)
    dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hab.le)]
  have he := midpoint_maximum hc hmid (by dsimp [F]; nlinarith) (by dsimp [F]; nlinarith) x hx
  exact sub_nonpos.mp he

end AmbidextrousSofa.Ordered
