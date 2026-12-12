import Rota.Selection

/-! Hall's condition for the six entries in the two reserved rows. -/
namespace Rota.Reduction
open Set Matroid Initial Function

variable {M : Board} {A : Color → Set Point} {d e : Color}

theorem Triples.separate (a : Triples A) (h : Input M) (de : d ≠ e)
    (diff : M.closure (A d) ≠ M.closure (A e))
    (line : ¬ ShareLine M (A d) (A e)) (C : Fin 3 → Set Point)
    (size : ∀ j, rk M (C j) = 3)
    (dist : Injective fun j => M.closure (C j)) :
    ∃ f : Fin 3 → Point, Injective f ∧
      ∀ j, f j ∈ A d ∪ A e ∧ f j ∉ M.closure (C j) := by
  classical
  let R (j : Fin 3) (x : Point) := x ∈ A d ∪ A e ∧ x ∉ M.closure (C j)
  have D : Disjoint (A d) (A e) := by
    refine disjoint_left.mpr fun x hd he => de ?_
    exact (mem_row_iff.mp (a.rows d hd)).symm.trans (mem_row_iff.mp (a.rows e he))
  suffices hall : ∀ s : Finset (Fin 3), s.card ≤
      (Finset.univ.filter fun x => ∃ j ∈ s, R j x).card by
    exact (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp (by convert hall using 1; congr!)
  intro s
  let N := Finset.univ.filter fun x => ∃ j ∈ s, R j x
  have nb (i) (hi : i ∈ s) (x) (hx : x ∈ A d ∪ A e) (out : x ∉ M.closure (C i)) :
      x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,hx,out⟩
  change s.card ≤ N.card
  by_cases small : s.card ≤ 1
  · rcases s.eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    apply small.trans
    apply Finset.card_pos.mpr
    by_contra hn
    have H : A d ∪ A e ⊆ M.closure (C j) :=
      fun x hx => Classical.byContradiction fun ho => hn ⟨x,nb j hj x hx ho⟩
    apply diff
    exact (span_of_inside (subset_union_left.trans H) (by rw [size,a.plane h])).trans
      (span_of_inside (subset_union_right.trans H) (by rw [size,a.plane h])).symm
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  let H := M.closure (C i) ∩ M.closure (C j)
  have r : rk M H ≤ 2 := Nat.le_of_lt_succ (low_inter (size i) (size j) (dist.ne ij))
  have b (k) : (A k ∩ H).ncard ≤ 2 :=
    (ind_le ((h.2 k).subset (inter_subset_left.trans (a.rows k))) inter_subset_right).trans r
  have few : (A d ∩ H).ncard + (A e ∩ H).ncard ≤ 3 := by
    have := b d
    have := b e
    by_contra! hgt
    exact line ⟨H,r,by omega,by omega⟩
  have sub : (A d ∪ A e) \ ((A d ∪ A e) ∩ H) ⊆ (N : Set Point) := by
    rintro x ⟨hx,hx'⟩
    by_contra hn
    exact hx' ⟨hx,Classical.byContradiction fun h' => hn (nb i hi x hx h'),Classical.byContradiction fun h' => hn (nb j hj x hx h')⟩
  have he := ncard_le_ncard sub
  rw [ncard_sdiff inter_subset_left,ncard_union_eq D,a.size,a.size,union_inter_distrib_right,
    ncard_union_eq (D.mono inter_subset_left inter_subset_left),ncard_coe_finset] at he
  have h3 := Finset.card_le_univ s
  rw [Fintype.card_fin] at h3
  omega

end Rota.Reduction
