import AmbidextrousSofa.SpanWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

def incident {N : ℕ} (p : Fin (N+2) → ℝ) (x : ℝ) (i j : Fin (N+1)) :=
  p i.castSucc<x ∧ p i.succ=x ∧ p j.castSucc=x ∧ x<p j.succ

noncomputable def cutSpeed {N : ℕ} (p : Fin (N+2) → ℝ) (t n db dc : Fin (N+1) → ℝ)
    (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i j, incident p x i j then
    (db h.choose_spec.choose.rev - dc h.choose.rev)/(n h.choose.rev+t h.choose_spec.choose.rev) else 0

theorem cutSpeed_fixed {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (t n db dc : Fin (N+1) → ℝ) : cutSpeed p t n db dc l=0 ∧ cutSpeed p t n db dc r=0 := by
  classical
  have nl : ¬∃ i j, incident p l i j := by
    rintro ⟨i,j,h,_,_,_⟩
    exact h.not_ge (hp.1 ▸ hp.2.2 (Fin.zero_le i.castSucc))
  have nr : ¬∃ i j, incident p r i j := by
    rintro ⟨i,j,_,_,_,h⟩
    exact h.not_ge (hp.2.1 ▸ hp.2.2 (Fin.le_last j.succ))
  simp [cutSpeed,nl,nr]

theorem cutSpeed_at {N : ℕ} {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (t n db dc : Fin (N+1) → ℝ) {u v : Span (Fin (N+1))}
    (hu : u ∈ activeSpans p) (hv : v ∈ activeSpans p) (h : u.hi=v.lo) :
    cutSpeed p t n db dc u.hi = (db v.label-dc u.label)/(n u.label+t v.label) := by
  classical
  obtain ⟨i,rfl,hi⟩ := mem_activeSpans.mp hu
  obtain ⟨j,rfl,hj⟩ := mem_activeSpans.mp hv
  change p i.succ=p j.castSucc at h
  have hinc : incident p (p i.succ) i j := ⟨hi,rfl,h.symm,h ▸ hj⟩
  have he : ∃ a b, incident p (p i.succ) a b := ⟨i,j,hinc⟩
  have hc := he.choose_spec.choose_spec
  obtain ⟨ha,hb⟩ := pair_identify hp hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hi rfl h.symm (h ▸ hj)
  change cutSpeed p t n db dc (p i.succ) = _
  rw [cutSpeed,dite_eq_left he]
  rw [hb,ha]

end AmbidextrousSofa.Ordered
