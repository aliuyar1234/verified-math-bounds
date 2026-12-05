import AmbidextrousSofa.OrderedPath
import AmbidextrousSofa.ActiveWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

noncomputable def activeSpans {N : ℕ} (p : Fin (N+2) → ℝ) : List (Span (Fin (N+1))) :=
  (spans p Fin.rev).filter fun s => s.lo < s.hi

theorem mem_activeSpans {N : ℕ} {p : Fin (N+2) → ℝ} {w : Span (Fin (N+1))} :
    w ∈ activeSpans p ↔ ∃ k : Fin (N+1), w=⟨k.rev,p k.castSucc,p k.succ⟩ ∧ p k.castSucc < p k.succ := by
  simp only [activeSpans,spans,List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,h⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨⟨i,rfl⟩,hi⟩

theorem activeSpans_adjacent {N : ℕ} {p : Fin (N+2) → ℝ} {l r : ℝ} (hp : p ∈ partitions N l r) :
    adjacent r l (activeSpans p) := by
  apply filter_adjacent
  · simpa only [hp.1,hp.2.1] using spans_adjacent (N+1) p Fin.rev
  · intro s hs
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hs
    exact hp.2.2 (Fin.castSucc_le_succ k)

theorem activeSpans_nonempty {N : ℕ} {p : Fin (N+2) → ℝ} {l r : ℝ} (hp : p ∈ partitions N l r)
    (h : l<r) : activeSpans p ≠ [] := by
  intro he
  have hh := activeSpans_adjacent hp
  rw [he] at hh
  exact h.ne hh

theorem activeSpans_order {N : ℕ} (p : Fin (N+2) → ℝ) :
    ((activeSpans p).map Span.label).Pairwise (fun i j => j < i) := by
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  unfold spans
  rw [List.ofFn_eq_map,List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp (fun h => Fin.rev_lt_rev.mpr h)

theorem sum_activeSpans {N : ℕ} {p : Fin (N+2) → ℝ} {l r : ℝ}
    (hp : p ∈ partitions N l r) (V : Span (Fin (N+1)) → ℝ) (zero : ∀ i w, V ⟨i,w,w⟩=0) :
    ((activeSpans p).map V).sum =
      ∑ i : Fin (N+1), V ⟨i.rev,p i.castSucc,p i.succ⟩ := by
  rw [← List.sum_ofFn]
  have hi : ∀ s ∈ spans p Fin.rev, ¬s.lo<s.hi → V s=0 := by
    intro w hw h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
    have hh := (hp.2.2 (Fin.castSucc_le_succ k)).antisymm (le_of_not_gt h)
    simpa [hh] using zero k.rev (p k.succ)
  have he : (((spans p Fin.rev).filter (fun s => s.lo<s.hi)).map V).sum =
      ((spans p Fin.rev).map V).sum := by
    generalize spans p Fin.rev = ls at hi ⊢
    induction ls with
    | nil => rfl
    | cons w ls ih =>
      have ht := ih (fun s hs => hi s (List.mem_cons_of_mem _ hs))
      by_cases hw : w.lo<w.hi <;> simp [hw,ht,hi w (by simp)]
  rw [activeSpans,he,spans,List.map_ofFn]
  rfl

theorem pair_identify {N : ℕ} {p : Fin (N+2) → ℝ} {l r : ℝ} (hp : p ∈ partitions N l r)
    {z : ℝ} {i j a b : Fin (N+1)}
    (hi : p i.castSucc<z) (hi' : p i.succ=z) (hj : p j.castSucc=z) (hj' : z<p j.succ)
    (ha : p a.castSucc<z) (ha' : p a.succ=z) (hb : p b.castSucc=z) (hb' : z<p b.succ) :
    i=a ∧ j=b := by
  constructor
  · rcases lt_trichotomy i a with h | h | h
    · have h' := hp.2.2 (show i.succ ≤ a.castSucc from h); linarith
    · exact h
    · have h' := hp.2.2 (show a.succ ≤ i.castSucc from h); linarith
  · rcases lt_trichotomy j b with h | h | h
    · have h' := hp.2.2 (show j.succ ≤ b.castSucc from h); linarith
    · exact h
    · have h' := hp.2.2 (show b.succ ≤ j.castSucc from h); linarith

theorem shared_cut_stationary {N : ℕ} (t n b c : Fin (N+1) → ℝ) (ok : ScheduleOK t n)
    {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue t n b c p=orderedIntegral t n b c l r)
    {u v : Span (Fin (N+1))} (hu : u ∈ activeSpans p) (hv : v ∈ activeSpans p) (h : u.hi=v.lo) :
    (n u.label + t v.label)*u.hi = n u.label-c u.label+b v.label := by
  obtain ⟨i,rfl,hi⟩ := mem_activeSpans.mp hu
  obtain ⟨j,rfl,hj⟩ := mem_activeSpans.mp hv
  change p i.succ=p j.castSucc at h
  have hL : l ≤ p i.castSucc := hp.1 ▸ hp.2.2 (Fin.zero_le i.castSucc)
  have hR : p j.succ ≤ r := hp.2.1 ▸ hp.2.2 (Fin.le_last j.succ)
  obtain ⟨a,b,_,ha,ha',hb,hb',_,_,hh⟩ := maximizing_internal_boundary t n b c ok hp opt
    (mem_range_self i.succ) ⟨hL.trans_lt hi,h ▸ hj.trans_le hR⟩
  obtain ⟨rfl,rfl⟩ := pair_identify hp hi rfl h.symm (h ▸ hj) ha ha' hb hb'
  exact hh

end AmbidextrousSofa.Ordered
