import AmbidextrousSofa.SpanWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

private theorem path_cap {α : Type*} (P : α → ℝ → ℝ) (v : α → ℝ) (M r : ℝ)
    (s : Span α) (ss : List (Span α)) (seq : adjacent r s.hi ss)
    (right : ∀ i, v i+P i r ≤ M)
    (step : ∀ u w, u ∈ s::ss → w ∈ s::ss → u.hi=w.lo →
      v u.label+P u.label u.hi-P w.label w.lo ≤ v w.label) :
    v s.label+P s.label s.lo+((s::ss).map (fun u => P u.label u.hi-P u.label u.lo)).sum ≤ M := by
  induction ss generalizing s with
  | nil =>
    change s.hi=r at seq
    simpa [seq] using right s.label
  | cons w ss ih =>
    have h := step s w (by simp) (by simp) seq.1.symm
    have hh := ih w seq.2 (fun u z hu hz => step u z (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hz))
    change v s.label+P s.label s.lo+
      ((P s.label s.hi-P s.label s.lo)+((w::ss).map (fun u => P u.label u.hi-P u.label u.lo)).sum) ≤ M
    linarith only [h,hh]

/-- A potential at each label bounds every maximizing ordered partition.
Only stationary switches strictly inside the interval need an edge inequality. -/
theorem bellman_upper {N : ℕ} (T n B C v : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r M : ℝ} (hlr : l<r)
    (left : ∀ i, -primitive (T i) (n i) (B i) (C i) l ≤ v i)
    (right : ∀ i, v i+primitive (T i) (n i) (B i) (C i) r ≤ M)
    (step : ∀ i j : Fin (N+1), j < i →
      let x := (n i-C i+B j)/(n i+T j)
      l<x → x<r → apex (T i) (n i) (B i) (C i) ≤ x → x ≤ apex (T j) (n j) (B j) (C j) →
      v i+primitive (T i) (n i) (B i) (C i) x-primitive (T j) (n j) (B j) (C j) x ≤ v j) :
    orderedIntegral T n B C l r ≤ M := by
  obtain ⟨p,hp,ho⟩ := optimal_partition T n B C hlr.le
  let P := fun i => primitive (T i) (n i) (B i) (C i)
  let score := fun (s : Span (Fin (N+1))) => P s.label s.hi-P s.label s.lo
  have he : ((activeSpans p).map score).sum = partitionValue T n B C p := by
    rw [sum_activeSpans hp score (by intro i w;dsimp [score];ring),partitionValue_eq_integrals T n B C
      (fun i => add_pos (ok.positiveLeft i) (ok.positiveRight i)) hp]
    apply Finset.sum_congr rfl
    intro i _
    exact (primitive_diff (add_pos (ok.positiveLeft i.rev) (ok.positiveRight i.rev))
      (hp.2.2 (Fin.castSucc_le_succ i))).symm
  have adj (u w) (hu : u ∈ activeSpans p) (hw : w ∈ activeSpans p) (huw : u.hi=w.lo) :
      v u.label+P u.label u.hi-P w.label w.lo ≤ v w.label := by
    obtain ⟨i,rfl,hi⟩ := mem_activeSpans.mp hu
    obtain ⟨j,rfl,hj⟩ := mem_activeSpans.mp hw
    change p i.succ=p j.castSucc at huw
    have hL : l ≤ p i.castSucc := hp.1 ▸ hp.2.2 (Fin.zero_le i.castSucc)
    have hR : p j.succ ≤ r := hp.2.1 ▸ hp.2.2 (Fin.le_last j.succ)
    have h₁ := hL.trans_lt hi
    have h₂ := huw ▸ hj.trans_le hR
    obtain ⟨a,b,hab,ha,ha',hb,hb',hA,hK,hs⟩ := maximizing_internal_boundary T n B C ok hp ho
      (mem_range_self i.succ) ⟨h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := pair_identify hp hi rfl huw.symm (huw ▸ hj) ha ha' hb hb'
    have hc : (n i.rev-C i.rev+B j.rev)/(n i.rev+T j.rev) = p i.succ := by
      apply (div_eq_iff (add_pos (ok.positiveRight _) (ok.positiveLeft _)).ne').mpr
      linarith only [hs]
    have hh := step i.rev j.rev (Fin.rev_lt_rev.mpr hab)
    dsimp only at hh
    rw [hc] at hh
    change v i.rev+P i.rev (p i.succ)-P j.rev (p j.castSucc) ≤ v j.rev
    rw [← huw]
    exact hh h₁ h₂ hA.le hK.le
  obtain ⟨s,ss,hss⟩ := List.exists_cons_of_ne_nil (activeSpans_nonempty hp hlr)
  have seq := activeSpans_adjacent hp
  rw [hss] at seq he adj
  have hh := path_cap P v M r s ss seq.2 right adj
  change v s.label+P s.label s.lo+((s::ss).map score).sum ≤ M at hh
  rw [he,ho,seq.1] at hh
  have hleft := left s.label
  change -P s.label l ≤ v s.label at hleft
  linarith

end AmbidextrousSofa.Ordered
