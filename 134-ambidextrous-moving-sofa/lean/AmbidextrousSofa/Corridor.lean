import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

namespace AmbidextrousSofa
open Set unitInterval

abbrev Plane := ℝ × ℝ

def firstHall : Set Plane :=
  {p | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ (0 ≤ p.1 ∨ p.2 ≤ 1)}

/-- Central reflection in (1/2,1/2), followed by vertical translation by gap. -/
def secondHall (gap : ℝ) : Set Plane :=
  {p | (1 - p.1, 1 + gap - p.2) ∈ firstHall}

/-- The finite vertical passage joins the entry strip at heights [0,1] to
the exit strip at heights [gap,gap+1]. -/
def corridor (gap : ℝ) : Set Plane :=
  (firstHall ∪ secondHall gap) ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1 + gap}

def middleStrip : Set Plane := {p | 0 ≤ p.1 ∧ p.1 ≤ 1}

def entryArm : Set Plane := {p | p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

def exitArm (gap : ℝ) : Set Plane :=
  {p | 1 < p.1 ∧ gap ≤ p.2 ∧ p.2 ≤ gap + 1}

theorem mem_secondHall {p : Plane} {gap : ℝ} :
    p ∈ secondHall gap ↔ 0 ≤ p.1 ∧ p.2 ≤ 1 + gap ∧ (p.1 ≤ 1 ∨ gap ≤ p.2) := by
  change (1 - p.1 ≤ 1 ∧ 0 ≤ 1 + gap - p.2 ∧ (0 ≤ 1 - p.1 ∨ 1 + gap - p.2 ≤ 1)) ↔ _
  constructor <;> rintro ⟨h, k, l | r⟩
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

theorem halls_inter_subset (gap : ℝ) : firstHall ∩ secondHall gap ⊆ middleStrip :=
  fun _ h => ⟨(mem_secondHall.mp h.2).1, h.1.1⟩

theorem firstHall_closed : IsClosed firstHall :=
  (isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_snd continuous_const)))

theorem secondHall_closed (gap : ℝ) : IsClosed (secondHall gap) :=
  firstHall_closed.preimage (f := fun p : Plane => (1 - p.1, 1 + gap - p.2)) (by fun_prop)

noncomputable def place (θ : ℝ) (v p : Plane) : Plane :=
  (Real.cos θ * p.1 - Real.sin θ * p.2 + v.1,
   Real.sin θ * p.1 + Real.cos θ * p.2 + v.2)

structure Motion where
  angle : C(I, ℝ)
  shift : C(I, Plane)

noncomputable def Motion.atTime (m : Motion) (t : I) := place (m.angle t) (m.shift t)

def Motion.Times (m : Motion) (s H : Set Plane) : Set I :=
  {t | ∀ p ∈ s, m.atTime t p ∈ H}

theorem Motion.times_closed (m : Motion) (s : Set Plane) {H : Set Plane}
    (hH : IsClosed H) : IsClosed (m.Times s H) := by
  have he : m.Times s H = ⋂ p ∈ s, (fun t => m.atTime t p) ⁻¹' H := by
    ext t
    simp [Times]
  rw [he]
  refine isClosed_biInter fun p _ => hH.preimage ?_
  unfold atTime place
  fun_prop

/-- Sufficient separation is a property of the corridors and body. It quantifies over
every rigid placement, independently of any proposed motion. -/
def Separated (s : Set Plane) (gap : ℝ) : Prop :=
  0 ≤ gap ∧ ∀ θ v, ¬ ((∃ p ∈ s, place θ v p ∈ entryArm) ∧
                        (∃ p ∈ s, place θ v p ∈ exitArm gap))

structure AdmitsMotion (s : Set Plane) (gap : ℝ) (m : Motion) : Prop where
  separated : Separated s gap
  startsStraight : m.angle 0 = 0
  enters : (0 : I) ∈ m.Times s entryArm
  exits : (1 : I) ∈ m.Times s (exitArm gap)
  stays : ∀ t, t ∈ m.Times s (corridor gap)

theorem Motion.hall_cover {m : Motion} {s : Set Plane} {gap : ℝ}
    (h : AdmitsMotion s gap m) (t : I) :
    t ∈ m.Times s firstHall ∪ m.Times s (secondHall gap) := by
  classical
  by_contra hn
  change ¬ ((∀ p ∈ s, m.atTime t p ∈ firstHall) ∨ ∀ p ∈ s, m.atTime t p ∈ secondHall gap) at hn
  push Not at hn
  obtain ⟨⟨p, hp, hn₁⟩, q, hq, hn₂⟩ := hn
  have hpC := h.stays t p hp
  have hqC := h.stays t q hq
  have hp₂ := mem_secondHall.mp (hpC.1.resolve_left hn₁)
  have hq₁ := hqC.1.resolve_right hn₂
  have hpX : 1 < (m.atTime t p).1 := by
    by_contra! hh
    exact hn₁ ⟨hh, hpC.2.1, Or.inl hp₂.1⟩
  have hqX : (m.atTime t q).1 < 0 := by
    by_contra! hh
    exact hn₂ (mem_secondHall.mpr ⟨hh, hqC.2.2, Or.inl hq₁.1⟩)
  exact h.separated.2 (m.angle t) (m.shift t)
    ⟨⟨q, hq, hqX, hqC.2.1, hq₁.2.2.resolve_left hqX.not_ge⟩,
     ⟨p, hp, hpX, hp₂.2.2.resolve_left hpX.not_ge, by simpa only [add_comm gap 1, Motion.atTime] using hp₂.2.1⟩⟩

/-- The first visit to the second closed set and the last visit to the first
closed set each give a point in the intersection. -/
theorem closed_handoffs {a b : Set I} (ha : IsClosed a) (hb : IsClosed b)
    (h0 : 0 ∈ a) (h1 : 1 ∈ b) (cover : ∀ t, t ∈ a ∪ b) :
    ∃ u v : I, u ≤ v ∧ u ∈ a ∩ b ∧ v ∈ a ∩ b ∧
      (∀ t ≤ u, t ∈ a) ∧ (∀ t ≥ v, t ∈ b) := by
  obtain ⟨u, hu⟩ := hb.isCompact.exists_isLeast ⟨1, h1⟩
  obtain ⟨v, hv⟩ := ha.isCompact.exists_isGreatest ⟨0, h0⟩
  have h0u : (0 : I) ≤ u := bot_le
  have hv1 : v ≤ (1 : I) := le_top
  obtain ⟨i, hi, hia, hib⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc : IsPreconnected (Icc 0 u)) a b ha hb (fun t _ => cover t)
    ⟨0, ⟨le_rfl, h0u⟩, h0⟩ ⟨u, ⟨h0u, le_rfl⟩, hu.1⟩
  obtain ⟨j, hj, hja, hjb⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Icc : IsPreconnected (Icc v 1)) a b ha hb (fun t _ => cover t)
    ⟨v, ⟨le_rfl, hv1⟩, hv.1⟩ ⟨1, ⟨hv1, le_rfl⟩, h1⟩
  obtain rfl : i = u := hi.2.antisymm (hu.2 hib)
  obtain rfl : j = v := (hv.2 hja).antisymm hj.1
  refine ⟨i, j, hv.2 hia, ⟨hia, hib⟩, ⟨hja, hjb⟩, ?_, ?_⟩
  · intro t ht
    rcases cover t with h | h
    · exact h
    · rwa [ht.antisymm (hu.2 h)]
  · intro t ht
    rcases cover t with h | h
    · rwa [(hv.2 h).antisymm ht]
    · exact h

theorem Motion.middle_visits {m : Motion} {s : Set Plane} {gap : ℝ}
    (h : AdmitsMotion s gap m) :
    ∃ u v : I, u ≤ v ∧ u ∈ m.Times s middleStrip ∧ v ∈ m.Times s middleStrip ∧
      (∀ t ≤ u, t ∈ m.Times s firstHall) ∧
      (∀ t ≥ v, t ∈ m.Times s (secondHall gap)) := by
  have h₀ : (0 : I) ∈ m.Times s firstHall := by
    intro p hp
    obtain ⟨hx, hy, hz⟩ := h.enters p hp
    exact ⟨hx.le.trans zero_le_one, hy, Or.inr hz⟩
  have h₁ : (1 : I) ∈ m.Times s (secondHall gap) := by
    intro p hp
    obtain ⟨hx, hy, hz⟩ := h.exits p hp
    exact mem_secondHall.mpr ⟨zero_le_one.trans hx.le, by linarith, Or.inr hy⟩
  obtain ⟨u, v, huv, hau, hav, he, hf⟩ := closed_handoffs
    (m.times_closed s firstHall_closed) (m.times_closed s (secondHall_closed gap))
    h₀ h₁ (fun t => m.hall_cover h t)
  exact ⟨u, v, huv, fun p hp => halls_inter_subset _ ⟨hau.1 p hp, hau.2 p hp⟩,
    fun p hp => halls_inter_subset _ ⟨hav.1 p hp, hav.2 p hp⟩, he, hf⟩

end AmbidextrousSofa
