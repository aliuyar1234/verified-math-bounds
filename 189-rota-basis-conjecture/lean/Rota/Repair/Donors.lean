import Rota.Repair.Crossing

namespace Rota.Reduction
open Set Matroid Initial Function

variable {M : Board} {p : Layout 5} {y b : Color} {H : Set Point}

theorem few_outside_rows (h : Input M) (hs : Sparse M) (r : rk M H = 4) (sz : H.ncard = 17)
    (i : Color) : (row i \ H).ncard ≤ 2 := by
  classical
  let t (j : Color) := (H ∩ row j).ncard
  let S := Finset.univ.filter fun j => 4 ≤ t j
  have le : S.card ≤ 2 := by
    by_contra! big
    obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := Finset.two_lt_card.mp big
    have m (j) (hj : j ∈ S) : rk M H ≤ (row j ∩ H).ncard := by
      rw [r,inter_comm]; exact (Finset.mem_filter.mp hj).2
    exact hs.not_three h ab ac bc (by rw [r]; decide) r.le (m a ma) (m b mb) (m c mc)
  let u (j : Color) := 3 + if 4 ≤ t j then 1 else 0
  have sub (j) (_ : j ∈ (Finset.univ : Finset Color)) : t j ≤ u j := by
    have upper : t j ≤ 4 :=
      (ind_le ((h.2 _).subset (inter_subset_right (s := H))) inter_subset_left).trans r.le
    unfold u; split <;> omega
  have ts : ∑ j, t j = 17 := by
    have m (i : Color) : {x : Point | x.1 = i} = row i := by ext; simp [mem_row_iff]
    rw [count_by Prod.fst] at sz
    simp_rw [m] at sz
    exact sz
  have us : ∑ j, u j ≤ 17 := by
    unfold u
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.card_filter]
    change 5 * 3 + S.card ≤ 17
    omega
  have eq := (Finset.sum_eq_sum_iff_of_le sub).mp (le_antisymm (Finset.sum_le_sum sub)
    (us.trans ts.ge)) i (Finset.mem_univ _)
  have cut := cut_count (row i) H
  have size : (row i).ncard = 5 := by
    rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,row_size]
  rw [inter_comm, size] at cut
  have lo : 3 ≤ t i := by rw [eq]; unfold u; omega
  unfold t at lo
  omega

theorem two_each (h : Input M) (hs : Sparse M) (r : rk M H = 4) (sub : column p y ⊆ H)
    (small : ∀ j, j ≠ y → (column p j \ H).ncard ≤ 2) :
    (∀ j, j ≠ y → (column p j \ H).ncard = 2) ∧ ∀ i : Color, (row i \ H).ncard ≤ 2 := by
  let D := Finset.univ.erase y
  let N (j) := (column p j \ H).ncard
  have eq : Hᶜ.ncard = ∑ j ∈ D, N j := by
    rw [count_col p]
    change ∑ j, N j = ∑ j ∈ D, N j
    rw [← Finset.sum_erase_add _ N (Finset.mem_univ y)]
    have ny : N y = 0 := by unfold N; rw [sdiff_eq_empty.mpr sub,ncard_empty]
    rw [ny,add_zero]
  have sub' (j) (hj : j ∈ D) : N j ≤ 2 := small j (Finset.mem_erase.mp hj).1
  have card : D.card = 4 := by
    unfold D; rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  have total : ∑ _j ∈ D, (2:Nat) = 8 := by rw [Finset.sum_const,card,smul_eq_mul]
  have ge := hs.bound h r (by decide) (by decide)
  have all := ncard_add_ncard_compl H
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] at all
  have le := Finset.sum_le_sum sub'
  rw [total,← eq] at le
  have sz : H.ncard = 17 := by omega
  have z : ∑ j ∈ D, N j = ∑ _j ∈ D, (2:Nat) := by rw [total,← eq]; omega
  exact ⟨fun j hj => (Finset.sum_eq_sum_iff_of_le sub').mp z j
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),few_outside_rows h hs r sz⟩

theorem disjoint_partner (by' : b ≠ y) (two : (column p b \ H).ncard = 2)
    (le : ∀ i : Color, (row i \ H).ncard ≤ 2) :
    ∃ c, c ≠ y ∧ c ≠ b ∧ ∀ i, ¬ (atRow p b i ∉ H ∧ atRow p c i ∉ H) := by
  classical
  by_contra! fail
  let D : Set Color := univ \ {y,b}
  have ex (c) (hc : c ∈ D) : ∃ i, atRow p b i ∉ H ∧ atRow p c i ∉ H :=
    fail c (by grind) (by grind)
  choose! i ib ic using ex
  have inj : InjOn (fun c => atRow p b (i c)) D := by
    intro c hc d hd e
    have he := row_inj p b e
    by_contra ne
    have cb : b ≠ c := by grind
    have db : b ≠ d := by grind
    apply (not_lt_of_ge (le (i c)))
    apply (two_lt_ncard_iff (Set.toFinite _)).mpr
    exact ⟨_,_,_,⟨at_mem_row p b (i c),ib c hc⟩,⟨at_mem_row p c (i c),ic c hc⟩,
      ⟨at_mem_row p d (i c),by rw [he]; exact ic d hd⟩,
      (col_inj p (i c)).ne cb,(col_inj p (i c)).ne db,(col_inj p (i c)).ne ne⟩
  have cnt := ncard_le_ncard_of_injOn _ (t := column p b \ H)
    (fun c hc => ⟨at_mem p b (i c),ib c hc⟩) inj
  unfold D at cnt
  rw [two,ncard_sdiff (subset_univ _),ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_fin,ncard_pair by'.symm] at cnt
  omega

def FiveDonors (M : Board) (p : Layout 5) (y b c : Color) : Prop :=
  let H := M.closure (column p y)
  let n (j) := (column p j \ H).ncard
  2 ≤ n b ∧ n c ≤ n b ∧
  (n b < 3 → 2 ≤ n c ∧ ∀ i, ¬ (atRow p b i ∉ H ∧ atRow p c i ∉ H)) ∧
  (3 ≤ n b → ∀ i j, i ≠ j → Cross M p y b c i j)

theorem five_donors (h : Input M) (hs : Sparse M) (q : Quality M p 4)
    (r : rk M (column p y) = 4) :
    ∃ b c, b ≠ y ∧ c ≠ y ∧ c ≠ b ∧ FiveDonors M p y b c := by
  let H := M.closure (column p y)
  let D := Finset.univ.erase y
  let n (i) := (column p i \ H).ncard
  have dm (i) : i ∈ D ↔ i ≠ y := by simp [D]
  have dn : D.Nonempty := by
    have sz : D.card = 4 := by unfold D; simp [Color]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨b,hb,max⟩ := Finset.exists_max_image D n dn
  have by' := (dm _).mp hb
  by_cases many : 3 ≤ n b
  · have cut := cut_count (column p b) H
    rw [col_card] at cut
    have few : (column p b ∩ H).ncard ≤ 2 := by unfold n at many; omega
    obtain ⟨c,cy,cb,cross⟩ := avoid_crossings h q by' few univ
      (fun i _ j _ => M.closure_subset_closure
        (insert_subset_iff.mpr ⟨at_mem _ _ _,singleton_subset_iff.mpr (at_mem _ _ _)⟩))
    exact ⟨b,c,by',cy,cb,(by decide : 2 ≤ 3).trans many,max c ((dm _).mpr cy),
      fun lt => (not_lt_of_ge many lt).elim,fun _ i j => cross i (mem_univ _) j (mem_univ _)⟩
  have small (i) (hi : i ≠ y) : (column p i \ H).ncard ≤ 2 :=
    (max i ((dm _).mpr hi)).trans (Nat.le_of_lt_succ (lt_of_not_ge many))
  obtain ⟨all,le⟩ := two_each h hs (show rk M H = 4 by rw [rk_cl,r]) (h.inside _) small
  obtain ⟨c,cy,cb,dis⟩ := disjoint_partner by' (all _ by') le
  exact ⟨b,c,by',cy,cb,(all _ by').ge,max c ((dm _).mpr cy),
    fun _ => ⟨(all _ cy).ge,dis⟩,fun big => (many big).elim⟩

end Rota.Reduction
