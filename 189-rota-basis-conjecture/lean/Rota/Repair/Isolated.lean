import Rota.Repair.Arrange
import Rota.Repair.IsoCounts
import Rota.Repair.IsolatedThreeRules
import Rota.Repair.IsolatedFourRules

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two
variable {M : Board} {d : ℕ} {p : Layout 5} {y b w : Color} {T : Set Point}

theorem third_donor (h : Input M) (hs : Sparse M) (s : Shape M p d y T) (hd : 1 ≤ d)
    (by' : b ≠ y) (lonely : ∀ x ∈ column p b, x.1 ≠ w → x ∈ M.closure (column p y)) :
    ∃ c, c ≠ y ∧ c ≠ b ∧ 3 ≤ (column p c \ M.closure (column p y)).ncard := by
  let H := M.closure (column p y)
  let N (i) := (column p i \ H).ncard
  have ny : N y = 0 := by unfold N H; rw [sdiff_eq_empty.mpr (h.inside _),ncard_empty]
  have nb : N b ≤ 1 := by
    have sub : column p b \ H ⊆ {atRow p b w} := by
      rintro x ⟨m,n⟩
      have eq : x.1 = w := Classical.byContradiction fun ne => n (lonely x m ne)
      obtain ⟨i,rfl⟩ := m
      change i = w at eq
      subst i; rfl
    exact (ncard_le_ncard sub).trans (ncard_singleton _).le
  by_contra! contra
  let D := (Finset.univ.erase y).erase b
  have m : b ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨by',Finset.mem_univ _⟩
  have sz : D.card = 3 := by
    unfold D
    rw [Finset.card_erase_of_mem m,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
  have le : ∑ i ∈ D, N i ≤ D.card • 2 := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    simp only [D,Finset.mem_erase] at hi
    exact Nat.le_of_lt_succ (contra i hi.2.1 hi.1)
  rw [sz,smul_eq_mul] at le
  have total : Hᶜ.ncard = (∑ i ∈ D, N i) + N b + N y := by
    rw [count_col p]
    change ∑ i, N i = _
    rw [← Finset.sum_erase_add _ N (Finset.mem_univ y),← Finset.sum_erase_add _ N m]
  have ub := hs.bound h (show rk M H = 4 by rw [rk_cl,s.rkH hd]) (by decide) (by decide)
  have size := ncard_add_ncard_compl H
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin] at size
  omega

theorem three_inj {a b c : Color} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    Injective (Split.three a b c) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> norm_num [Split.three] at e ⊢ <;> grind

theorem exclude_isolated (h : Input M) (hs : Sparse M) (hd : d = 3 ∨ d = 4)
    (hn : ¬ ∃ p', Stage M p' 4 ∧ Quality M p' (d+1)) : ¬ Isolated M d := by
  classical
  rintro ⟨p,y,b,w,T,s,by',out,avoid,lonely⟩
  let H := M.closure (column p y)
  obtain ⟨c,cy,cb,big⟩ := third_donor h hs s (by omega) by' lonely
  let g := Split.three y b c
  have gi : Injective g := three_inj by' cy cb
  let pr (i : Color) := if atRow p y i ∈ T then
      (if atRow p c i ∈ H then 2 else 3) else (if i = w then 1 else 0)
  obtain ⟨e,fr,ant⟩ := arrange s pr (by intro i; unfold pr; split_ifs <;> simp_all)
  let k : Color := ⟨d,by omega⟩
  have ew : e k = w := by
    have nw : atRow p y w ∉ T := fun m => out _ m rfl
    have m : ¬ (e.symm w).val < d := fun lt => nw (by
      have hh := (fr _).mpr lt; rwa [e.apply_symm_apply] at hh)
    have mk : atRow p y (e k) ∉ T := mt (fr k).mp (Nat.lt_irrefl d)
    have le := ant (show k ≤ e.symm w from le_of_not_gt m)
    by_contra ne
    simp [comp,pr,e.apply_symm_apply,nw,mk,ne] at le
  have bw : atRow p b w ∉ H := by
    intro m
    have sub : column p b ⊆ H := by
      rintro x mx
      by_cases eq : x.1 = w
      · obtain ⟨i,rfl⟩ := mx
        change i = w at eq
        subst i; exact m
      exact lonely _ mx eq
    have le := ind_le (s.rest b by') sub
    rw [col_card,rk_cl,s.rkH (by omega)] at le
    omega
  have st := s.stage (by omega)
  let I := interpretation M (window p g e)
  have frame := middle_frame h hs gi hd (show Shape M p d (g 0) T from s) fr
  obtain ⟨_,count,ob',oz'⟩ := hyper_tests h gi e (s.rkH (by omega)) (frame.deletions 0 (by omega))
  have pick : IsoSelected d I := by
    refine ⟨?_,?_,big.trans count.ge,?_⟩
    · intro i
      obtain ⟨ind,sub,eq⟩ := front_basis gi hd (show Shape M p d (g 0) T from s) fr
      rw [ob,Nat.add_comm 5]
      apply (escape h (window_inj p gi e) ind sub 1 (by decide) i).mpr
      rw [eq]; exact avoid _ (at_mem p b (e i))
    · intro i
      rw [ob']
      change atRow p b (e i) ∉ H ↔ i.val = d
      constructor
      · intro x
        have eq : e i = w := Classical.byContradiction fun ne => x (lonely _ (at_mem p b _) ne)
        exact congrArg Fin.val (e.injective (eq.trans ew.symm))
      intro eq
      rw [show i = k from Fin.ext eq,ew]; exact bw
    intro i j le less hj
    have mi := (fr i).mpr (lt_of_le_of_lt (show i.val ≤ j.val from le) less)
    have mj := (fr j).mpr less
    have o : atRow p c (e j) ∉ H := (oz' _).mp hj
    apply (oz' _).mpr
    intro inn
    have inside : atRow p c (e i) ∈ H := inn
    have ll := ant le
    simp [comp,pr,mi,mj,o,inside] at ll
  have stuck' := stuck st gi e s.bad hn
  have noG := no_gain st gi e s.bad hd hn
  rcases hd with rfl|rfl
  · exact IsolatedThree.impossible _ frame stuck' noG (iso_three frame pick)
  exact IsolatedFour.impossible _ frame stuck' noG (iso_four frame pick)

end Rota.Fifteen.Repair
