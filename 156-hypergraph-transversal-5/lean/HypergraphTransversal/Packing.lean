import HypergraphTransversal.Counting
import HypergraphTransversal.PackingExchange

namespace HypergraphTransversal.Packing

private theorem indicator_filter (L : List α) (p : α → Bool) :
    mass L (fun x => if p x then 1 else 0) = (L.filter p).length := by
  rw [mass_indicator, List.countP_eq_length_filter]

private theorem incidence_bound [DecidableEq α] (X S Y : List α) (M t : Nat)
    (adj : α → α → Bool) (hsymm : ∀ a b, adj a b = adj b a)
    (hdeg : ∀ x ∈ S, (Y.filter (adj x)).length ≤ M)
    (hprivate : ∀ x ∈ S, (Y.filter (fun y => decide (S.filter (adj y) = [x]))).length + 2 ≤ t)
    (hnbr : ∀ y ∈ Y, 0 < (S.filter (adj y)).length)
    (hpart : X.length = S.length + Y.length) :
    2 * X.length ≤ (M + t) * S.length := by
  let linked := fun y x => if adj y x then 1 else 0
  let privateAt := fun y x => if S.filter (adj y) = [x] then 1 else 0
  have two : ∀ y ∈ Y, 2 ≤ mass S (linked y) + mass S (privateAt y) := by
    intro y hy
    have ha := hnbr y hy
    have hl : mass S (linked y) = (S.filter (adj y)).length := indicator_filter _ _
    rw [hl]
    by_cases h : (S.filter (adj y)).length = 1
    · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h
      have hxS : x ∈ S := (List.mem_filter.mp (show x ∈ S.filter (adj y) by simp [hx])).1
      have hp : mass S (privateAt y) =
          S.countP (fun z => decide (S.filter (adj y) = [z])) := by
        simpa [privateAt] using mass_indicator S (fun z => decide (S.filter (adj y) = [z]))
      have hpos : 0 < S.countP (fun z => decide (S.filter (adj y) = [z])) :=
        List.countP_pos_iff.mpr ⟨x,hxS,by simp [hx]⟩
      omega
    · omega
  have lower := mass_mono Y (f := fun _ => 2)
    (g := fun y => mass S (linked y) + mass S (privateAt y)) two
  rw [mass_const, mass_add, mass_swap, mass_swap Y S privateAt] at lower
  have upper := mass_mono S (f := fun x => mass Y (fun y => linked y x) +
      (mass Y (fun y => privateAt y x) + 2)) (g := fun _ => M+t) (by
    intro x hx
    apply Nat.add_le_add
    · rw [mass_congr Y (g := fun y => if adj x y then 1 else 0)
          (fun y _ => by simp only [linked, hsymm y x]), indicator_filter]
      exact hdeg x hx
    · have hp : mass Y (fun y => privateAt y x) =
          (Y.filter fun y => decide (S.filter (adj y) = [x])).length := by
        simpa [privateAt] using indicator_filter Y (fun y => decide (S.filter (adj y) = [x]))
      rw [hp]
      exact hprivate x hx)
  rw [mass_add, mass_add, mass_const S 2, mass_const] at upper
  omega

/-- The maximum independent set either pays for the packing move or there is
    a clique of the exact size used in the trace calculation. -/
theorem packing_or_clique [DecidableEq α] (X : List α) (hX : X.Nodup) (hne : X ≠ [])
    (adj : α → α → Bool) (hsymm : ∀ a b, adj a b = adj b a)
    (M t : Nat) (_ht : 2 ≤ t) (hdeg : ∀ x ∈ X, (X.filter (adj x)).length ≤ M) :
    (∃ C : List α, C.Nodup ∧ C ⊆ X ∧ C.length = t ∧ Clique adj C) ∨
    (∃ S : List α, S.Nodup ∧ S ⊆ X ∧ S ≠ [] ∧ Independent adj S ∧
      2 * X.length ≤ (M+t)*S.length) := by
  by_cases hc : ∃ C : List α, C.Nodup ∧ C ⊆ X ∧ C.length = t ∧ Clique adj C
  · exact Or.inl hc
  obtain ⟨S,hS,hsub,hne',hi,hnbr,hcl⟩ := packing_structure X hX hne adj hsymm
  refine Or.inr ⟨S,hS,hsub,hne',hi,?_⟩
  let Y := X.filter (fun y => y ∉ S)
  have hy : ∀ y ∈ Y, y ∈ X ∧ y ∉ S := by simp [Y]
  have hpart : X.length = S.length + Y.length := by
    have hh := List.length_eq_countP_add_countP (fun y => decide (y ∈ S)) (l := X)
    have hm := indicator_size hX hS hsub
    have hm' := mass_indicator X (fun y => decide (y ∈ S))
    simp only [decide_eq_true_eq] at hm'
    rw [← hm',hm,List.countP_eq_length_filter] at hh
    simpa [Y] using hh
  apply incidence_bound X S Y M t adj hsymm _ _ (fun y hy' =>
    hnbr y (hy y hy').1 (hy y hy').2) hpart
  · intro x hx
    have hYX : Y.Sublist X := List.filter_sublist
    exact Nat.le_trans ((hYX.filter (adj x)).length_le) (hdeg _ (hsub hx))
  · intro x hx
    let P := Y.filter (fun y => decide (S.filter (adj y) = [x]))
    have hPC : Clique adj (x :: P) := hcl x hx
    have hnd : (x :: P).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨fun h => (hy _ (List.mem_filter.mp h).1).2 hx, ?_⟩
      exact (hX.filter _).filter _
    have hPX : x :: P ⊆ X := by
      intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact hsub hx
      · exact (hy _ (List.mem_filter.mp h).1).1
    change P.length + 2 ≤ t
    by_cases h : t ≤ (x :: P).length
    · exfalso
      apply hc
      refine ⟨(x :: P).take t,hnd.take,(fun {_} hh => hPX (List.mem_of_mem_take hh)),
        by rw [List.length_take, Nat.min_eq_left h],?_⟩
      exact fun a ha b hb => hPC a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
    · simp at h
      omega

theorem packing_slot_bound {M t N s : Nat} (ht : t ≤ M + 2)
    (pack : 2*N ≤ (M+t)*s) : (M+2-t)*s ≤ 2*((M+1)*s-N) := by
  have bal := Nat.sub_add_cancel ht
  have counted := congrArg (· * s) bal
  rw [Nat.add_mul, Nat.add_mul] at counted
  rw [Nat.add_mul] at pack
  rw [Nat.add_mul,Nat.one_mul]
  omega

end HypergraphTransversal.Packing
