import HypergraphTransversal.Counting
import HypergraphTransversal.Profiles
import HypergraphTransversal.GreedyCeil

namespace HypergraphTransversal

private theorem list_max_witness (f : α → Nat) (V : List α) (hV : V ≠ []) :
    ∃ x ∈ V, ∀ y ∈ V, f y ≤ f x := by
  induction V with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    · obtain ⟨v,hv,hm⟩ := ih h
      by_cases hh : f x ≤ f v
      · refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hh
        · exact hm _ hy
      · refine ⟨x,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · have := hm _ hy
          omega

private theorem incidence_peak [DecidableEq α] (V : List α) (E : List (List α))
    (hv : V.Nodup) (hne : V ≠ []) (he : ∀ e ∈ E, e.Nodup ∧ e ⊆ V) :
    ∃ v ∈ V, (E.map List.length).sum ≤
      E.countP (fun e => v ∈ e) * V.length := by
  let hits := fun v : α => E.countP (fun e => v ∈ e)
  obtain ⟨v,hv',hm⟩ := list_max_witness hits V hne
  refine ⟨v,hv',?_⟩
  have swap : mass E List.length = mass V hits := by
    calc
      mass E List.length = mass E (fun e => mass V (fun y => if y ∈ e then 1 else 0)) := by
        apply mass_congr
        intro e h
        exact (indicator_size hv (he _ h).1 (he _ h).2).symm
      _ = mass V (fun y => mass E (fun e => if y ∈ e then 1 else 0)) := mass_swap _ _ _
      _ = mass V hits := by
        apply mass_congr
        intro y _
        simpa [hits] using mass_indicator E (fun e => decide (y ∈ e))
  calc
    mass E List.length = mass V hits := swap
    _ ≤ mass V (fun _ => hits v) := mass_mono V hm
    _ = _ := mass_const V (hits v)

theorem greedy_cover [DecidableEq α] (A : List Nat) (V : List α) (E : List (List α))
    (b : Nat) (hv : V.Nodup) (he : ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e ⊆ V)
    (hb : E.length ≤ b)
    (lower : ∀ F : List (List α), F.Sublist E → (A.take F.length).sum ≤ (F.map List.length).sum) :
    ∃ T : List α, T.Nodup ∧ T ⊆ V ∧ (∀ e ∈ E, ∃ v ∈ T, v ∈ e) ∧
      T.length ≤ Profiles.greedy A V.length b := by
  induction hlen : V.length generalizing V E b with
  | zero =>
    have hV : V = [] := List.length_eq_zero_iff.mp hlen
    subst V
    have hE : E = [] := by
      by_cases h : E = []
      · exact h
      · obtain ⟨e,he'⟩ := List.exists_mem_of_ne_nil E h
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil e (he e he').2.1
        exact False.elim (List.not_mem_nil ((he e he').2.2 hx))
    subst E
    exact ⟨[],by simp,by simp,by simp,Nat.zero_le _⟩
  | succ u ih =>
    by_cases hE : E = []
    · subst E
      exact ⟨[],by simp,by simp,by simp,Nat.zero_le _⟩
    have hV : V ≠ [] := by intro h; simp [h] at hlen
    have hb' : b ≠ 0 := by
      intro h
      have hz : E.length = 0 := by omega
      exact hE (List.length_eq_zero_iff.mp hz)
    obtain ⟨v,hv',hpeak⟩ := incidence_peak V E hv hV (fun e h => ⟨(he e h).1,(he e h).2.2⟩)
    let E' := E.filter (fun e => decide (v ∉ e))
    let budget := fun a => a - ((((A.take a).map (fun s => min s (u+1))).sum+u)/(u+1))
    have cap : ((A.take E.length).map (fun s => min s (u+1))).sum ≤ (A.take E.length).sum := by
      simpa [mass] using (mass_mono (A.take E.length) (f := fun s => min s (u+1))
        (g := fun s => s) (fun s _ => Nat.min_le_left _ _))
    have hneed := Nat.le_trans cap (Nat.le_trans (lower E (.refl E)) hpeak)
    rw [hlen] at hneed
    have hpay : (((A.take E.length).map (fun s => min s (u+1))).sum+u)/(u+1) ≤
        E.countP (fun e => v ∈ e) := by
      apply (Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos u)).mpr
      rw [Nat.mul_comm (u+1)]
      exact Nat.add_le_add_right hneed u
    have hsplit : E.length = E.countP (fun e => v ∈ e) + E'.length := by
      have h := List.length_eq_countP_add_countP (fun e : List α => decide (v ∈ e)) (l := E)
      simpa [E',List.countP_eq_length_filter] using h
    have hE' : E'.length ≤ budget b :=
      Nat.le_trans (show E'.length ≤ budget E.length by dsimp [budget]; omega)
        (Profiles.greedy_remaining_mono A u hb)
    have hlen' : (V.erase v).length = u := by simp [hv',hlen]
    have hedges : ∀ e ∈ E', e.Nodup ∧ e ≠ [] ∧ e ⊆ V.erase v := by
      intro e hm
      obtain ⟨h,hh⟩ := List.mem_filter.mp hm
      have hnot : v ∉ e := by simpa using hh
      refine ⟨(he e h).1,(he e h).2.1,?_⟩
      intro x hx
      exact hv.mem_erase_iff.mpr ⟨fun h => hnot (h ▸ hx),(he e h).2.2 hx⟩
    obtain ⟨T,ht,hs,hc,hl⟩ := ih (V.erase v) E' (budget b) (hv.erase _) hedges hE'
      (fun F hF => lower _ (hF.trans List.filter_sublist)) hlen'
    refine ⟨v :: T,List.nodup_cons.mpr ⟨fun h => hv.not_mem_erase (hs h),ht⟩,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv'
      · exact List.erase_subset (hs hx)
    · intro e hh
      by_cases h : v ∈ e
      · exact ⟨v,by simp,h⟩
      · obtain ⟨x,hx,hx'⟩ := hc e (List.mem_filter.mpr ⟨hh,by simpa using h⟩)
        exact ⟨x,List.mem_cons_of_mem _ hx,hx'⟩
    · simp only [Profiles.greedy, ite_eq_right hb', List.length_cons, Nat.add_comm 1]
      exact Nat.succ_le_succ hl

end HypergraphTransversal
