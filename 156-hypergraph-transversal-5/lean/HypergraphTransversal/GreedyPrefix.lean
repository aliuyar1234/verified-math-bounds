import Std

namespace HypergraphTransversal.Profiles

private theorem prefix_sum_sublist {A P : List Nat} (sub : P.Sublist A)
    (sorted : A.Pairwise (· ≤ ·)) : (A.take P.length).sum ≤ P.sum := by
  induction sub with
  | slnil => simp
  | @cons P A x sub ih =>
    have hlen := sub.length_le
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp sorted
    have hind := ih ht
    cases P with
    | nil => simp
    | cons y ys =>
      have hi : ys.length < A.length := by simp only [List.length_cons] at hlen; omega
      have hxy := hl A[ys.length] (List.getElem_mem hi)
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons] at hind ⊢
      rw [List.take_succ_eq_append_getElem hi, List.sum_append_nat, List.sum_singleton] at hind
      omega
  | cons_cons x sub ih =>
    obtain ⟨_,ht⟩ := List.pairwise_cons.mp sorted
    simpa using Nat.add_le_add_left (ih ht) x

theorem prefix_sum_le {A X P : List Nat} (sorted : A.Pairwise (· ≤ ·))
    (perm : X.Perm A) (sub : P.Sublist X) : (A.take P.length).sum ≤ P.sum := by
  obtain ⟨Y,hy,hsub⟩ := List.exists_perm_sublist sub perm
  rw [← hy.length_eq, ← hy.sum_nat]
  exact prefix_sum_sublist hsub sorted

theorem prefix_take_sum_le {A X P : List Nat} (sorted : A.Pairwise (· ≤ ·))
    (perm : X.Perm A) (sub : P.Sublist X) {c : Nat} (hlen : P.length ≤ c) :
    ((A.take c).take P.length).sum ≤ P.sum := by
  rw [List.take_take, Nat.min_eq_left hlen]
  exact prefix_sum_le sorted perm sub

theorem map_erase_perm [DecidableEq α] (f : α → Nat) {E : List α} {e : α} (he : e ∈ E) :
    ((E.erase e).map f).Perm ((E.map f).erase (f e)) := by
  have hp := (List.perm_cons_erase he).map f
  have hm : f e ∈ E.map f := List.mem_map.mpr ⟨e,he,rfl⟩
  exact (hp.symm.trans (List.perm_cons_erase hm)).cons_inv

/-- The selected source occurrence is unavailable to every residual family. -/
theorem prefix_after_source [DecidableEq α] {A : List Nat} {E F : List α}
    (size : α → Nat) (keep : α → Bool) {source : α} (member : source ∈ E)
    (removed : keep source = false) (order : A.Pairwise (· ≤ ·))
    (sizes : (E.map size).Perm A) (residual : F.Sublist (E.filter keep))
    {c : Nat} (hlen : F.length ≤ c) :
    (((A.erase (size source)).take c).take F.length).sum ≤ (F.map size).sum := by
  have hn : source ∉ E.filter keep := by simp [removed]
  have sub : (E.filter keep).Sublist (E.erase source) := by
    simpa [List.erase_of_not_mem hn] using
      (List.Sublist.erase source (List.filter_sublist (p := keep) (l := E)))
  have hperm := (map_erase_perm size member).trans (sizes.erase (size source))
  simpa using prefix_take_sum_le (order.sublist List.erase_sublist) hperm
    ((residual.trans sub).map size) (by simpa using hlen)

end HypergraphTransversal.Profiles
