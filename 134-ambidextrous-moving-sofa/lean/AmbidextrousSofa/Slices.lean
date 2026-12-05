import AmbidextrousSofa.Barrier
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace AmbidextrousSofa.Slices
open Set MeasureTheory

def fiber (s : Set Plane) (x : ℝ) : Set ℝ := {y | (x,y) ∈ s}

noncomputable def lower (s : Set Plane) (x : ℝ) : ℝ := sInf (fiber s x)
noncomputable def upper (s : Set Plane) (x : ℝ) : ℝ := sSup (fiber s x)

theorem fiber_compact {s : Set Plane} (hs : IsCompact s) (x : ℝ) :
    IsCompact (fiber s x) := by
  have he : fiber s x = Prod.snd '' (s ∩ {p | p.1 = x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y), ⟨hy,rfl⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, ⟨h, rfl⟩, rfl⟩
      exact h
  rw [he]
  exact (hs.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem fiber_nonempty {s : Set Plane} {x : ℝ} :
    (fiber s x).Nonempty ↔ x ∈ Prod.fst '' s := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x,y), hy, rfl⟩
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    exact ⟨b,h⟩

theorem extrema_mem {s : Set Plane} (hs : IsCompact s) {x : ℝ}
    (hx : x ∈ Prod.fst '' s) :
    (x,lower s x) ∈ s ∧ (x,upper s x) ∈ s :=
  ⟨(fiber_compact hs x).sInf_mem (fiber_nonempty.mpr hx),
    (fiber_compact hs x).sSup_mem (fiber_nonempty.mpr hx)⟩

theorem fiber_interval {s : Set Plane} (hs : IsCompact s) (x : ℝ) :
    fiber s x ⊆ Icc (lower s x) (upper s x) := fun _ h =>
  ⟨csInf_le (fiber_compact hs x).bddBelow h, le_csSup (fiber_compact hs x).bddAbove h⟩

theorem lower_measurable {s : Set Plane} (hs : IsCompact s) : Measurable (lower s) := by
  classical
  apply measurable_of_Iic
  intro t
  let a := Prod.fst '' (s ∩ {p | p.2 ≤ t})
  let e := (Prod.fst '' s)ᶜ
  have ha : IsCompact a := (hs.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst
  have he : MeasurableSet e := (hs.image continuous_fst).isClosed.measurableSet.compl
  have eq : lower s ⁻¹' Iic t = a ∪ (if 0 ≤ t then e else ∅) := by
    ext x
    by_cases hx : x ∈ Prod.fst '' s
    · have hnot : x ∉ (if 0 ≤ t then e else ∅) := by split <;> simp_all [e]
      change lower s x ≤ t ↔ x ∈ a ∨ _
      rw [or_iff_left hnot]
      constructor
      · intro h
        exact ⟨(x, lower s x), ⟨(extrema_mem hs hx).1, h⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨h, hab⟩, rfl⟩
        exact ((fiber_interval hs a) h).1.trans hab
    · have hf := Set.not_nonempty_iff_eq_empty.mp (mt fiber_nonempty.mp hx)
      have hnot : x ∉ a := by rintro ⟨p,h,rfl⟩; exact hx ⟨p,h.1,rfl⟩
      have hzero : lower s x = 0 := by simp [lower,hf]
      by_cases h : 0 ≤ t <;> simp [h, e, hx, hnot, hzero]
  rw [eq]
  split <;> simp [ha.measurableSet, he]

theorem upper_measurable {s : Set Plane} (hs : IsCompact s) : Measurable (upper s) := by
  classical
  apply measurable_of_Ici
  intro t
  let a := Prod.fst '' (s ∩ {p | t ≤ p.2})
  let e := (Prod.fst '' s)ᶜ
  have ha : IsCompact a := (hs.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst
  have he : MeasurableSet e := (hs.image continuous_fst).isClosed.measurableSet.compl
  have eq : upper s ⁻¹' Ici t = a ∪ (if t ≤ 0 then e else ∅) := by
    ext x
    by_cases hx : x ∈ Prod.fst '' s
    · have hnot : x ∉ (if t ≤ 0 then e else ∅) := by split <;> simp_all [e]
      change t ≤ upper s x ↔ x ∈ a ∨ _
      rw [or_iff_left hnot]
      constructor
      · intro h
        exact ⟨(x, upper s x), ⟨(extrema_mem hs hx).2, h⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨h, hab⟩, rfl⟩
        exact hab.trans (((fiber_interval hs a) h).2)
    · have hf := Set.not_nonempty_iff_eq_empty.mp (mt fiber_nonempty.mp hx)
      have hnot : x ∉ a := by rintro ⟨p,h,rfl⟩; exact hx ⟨p,h.1,rfl⟩
      have hzero : upper s x = 0 := by simp [upper,hf]
      by_cases h : t ≤ 0 <;> simp [h, e, hx, hnot, hzero]
  rw [eq]
  split <;> simp [ha.measurableSet, he]

theorem integrated_slice_bound {s : Set Plane} (hs : IsCompact s)
    (proj : Prod.fst '' s ⊆ Icc 0 1) :
    volume s ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (upper s x - lower s x) := by
  classical
  rw [Measure.volume_eq_prod, Measure.prod_apply hs.measurableSet, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx, ← Real.volume_Icc]
    exact measure_mono (fiber_interval hs x)
  · rw [indicator_of_notMem hx]
    have he := Set.not_nonempty_iff_eq_empty.mp (mt (fun h => proj (fiber_nonempty.mp h)) hx)
    change volume (fiber s x) ≤ 0
    simp [he]

end AmbidextrousSofa.Slices
