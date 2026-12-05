import AmbidextrousSofa.OptimalCuts
import AmbidextrousSofa.ReferenceWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

structure ScheduleOK {N : ℕ} (t n : Fin (N+1) → ℝ) : Prop where
  positiveLeft : ∀ i, 0 < t i
  positiveRight : ∀ i, 0 < n i
  leftOrder : StrictMono t
  rightOrder : StrictAnti n

theorem maximizing_internal_boundary {N : ℕ} (t n b c : Fin (N+1) → ℝ)
    (ok : ScheduleOK t n) {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue t n b c p = orderedIntegral t n b c l r)
    {z : ℝ} (hz : z ∈ range p) (inside : z ∈ Ioo l r) :
    ∃ i j : Fin (N+1), i < j ∧ p i.castSucc < z ∧ p i.succ=z ∧ p j.castSucc=z ∧ z<p j.succ ∧
      apex (t i.rev) (n i.rev) (b i.rev) (c i.rev) < z ∧
      z < apex (t j.rev) (n j.rev) (b j.rev) (c j.rev) ∧
      (n i.rev+t j.rev)*z = n i.rev-c i.rev+b j.rev := by
  let f := fun i : Fin (N+1) => tent (t i.rev) (n i.rev) (b i.rev) (c i.rev)
  have he (q : Fin (N+2) → ℝ) (hq : q ∈ partitions N l r) :
      partitionValue t n b c q = labelScore f q :=
    partitionValue_eq_integrals t n b c (fun k => add_pos (ok.positiveLeft k) (ok.positiveRight k)) hq
  have hm (q : Fin (N+2) → ℝ) (hq : q ∈ partitions N l r) :
      labelScore f q ≤ labelScore f p := by
    rw [← he q hq,← he p hp,opt]
    exact le_csSup ((partitions_compact N l r).image (partitionValue_continuous ..)).bddAbove ⟨q,hq,rfl⟩
  obtain ⟨i,j,hij,hi₁,hi₂,hj₁,hj₂,hcut⟩ := access_optimal_switch f hp hm hz inside
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  obtain ⟨ha,hb,hx⟩ := optimal_switch
    (add_pos (ok.positiveLeft i.rev) (ok.positiveRight i.rev))
    (add_pos (ok.positiveLeft j.rev) (ok.positiveRight j.rev))
    (ok.leftOrder hrev) (ok.rightOrder hrev) hcut
  exact ⟨i,j,hij,hi₁,hi₂,hj₁,hj₂,ha,hb,hx⟩

private theorem clamp_global {a l r L R : ℝ} (hl : L ≤ l) (hr : r ≤ R)
    (hlr : l ≤ r) (ha : l=L ∨ l≤a) (hb : r=R ∨ a≤r) :
    max l (min r a) = max L (min R a) := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [min_eq_right hb,min_eq_right (hb.trans hr)]
  · by_cases hx : a ≤ r
    · rw [min_eq_right hx,max_eq_right ha,max_eq_right (hl.trans ha)]
    · rw [min_eq_left (le_of_not_ge hx),max_eq_right hlr,max_eq_right (hl.trans hlr)]
  · rw [min_eq_right hb,min_eq_right (hb.trans hr),max_eq_right ha,max_eq_right (hl.trans ha)]

theorem maximizing_peaks_global {N : ℕ} (t n b c : Fin (N+1) → ℝ)
    (ok : ScheduleOK t n) {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue t n b c p = orderedIntegral t n b c l r)
    {k : Fin (N+1)} (hk : k ∈ segmentList p) :
    clippedPeak (t k.rev) (n k.rev) (b k.rev) (c k.rev) (p k.castSucc) (p k.succ) =
      clippedPeak (t k.rev) (n k.rev) (b k.rev) (c k.rev) l r := by
  have hpos := (mem_segmentList p k).mp hk
  have hl : l ≤ p k.castSucc := hp.1 ▸ hp.2.2 (Fin.zero_le k.castSucc)
  have hr : p k.succ ≤ r := hp.2.1 ▸ hp.2.2 (Fin.le_last k.succ)
  apply clamp_global hl hr hpos.le
  · rcases hl.lt_or_eq with h | h
    · right
      obtain ⟨i,j,_,_,_,hj₁,hj₂,_,ha,_⟩ := maximizing_internal_boundary t n b c ok hp opt
        (mem_range_self k.castSucc) ⟨h,hpos.trans_le hr⟩
      rcases lt_trichotomy j k with hj | rfl | hj
      · have hv := hp.2.2 (show j.succ ≤ k.castSucc from hj)
        linarith
      · exact ha.le
      · have hv := hp.2.2 (show k.succ ≤ j.castSucc from hj)
        linarith
    · exact Or.inl h.symm
  · rcases hr.lt_or_eq with h | h
    · right
      obtain ⟨i,j,_,hi₁,hi₂,_,_,ha,_,_⟩ := maximizing_internal_boundary t n b c ok hp opt
        (mem_range_self k.succ) ⟨hl.trans_lt hpos,h⟩
      rcases lt_trichotomy i k with hi | rfl | hi
      · have hv := hp.2.2 (show i.succ ≤ k.castSucc from hi)
        linarith
      · exact ha.le
      · have hv := hp.2.2 (show k.succ ≤ i.castSucc from hi)
        linarith
    · exact Or.inl h

end AmbidextrousSofa.Ordered
