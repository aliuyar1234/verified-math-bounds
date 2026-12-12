import Rota.Repair.Donors

namespace Rota.Fifteen.Repair
open Initial

/-- Among four columns choose two respecting the line, both planes and the hyperplane. -/
theorem pair_bounds (D : Finset Color) (sz : D.card = 4) (K J L H : Color → Nat)
    (bounds : ∀ i ∈ D, K i ≤ 2 ∧ J i ≤ 3 ∧ L i ≤ 3 ∧ H i ≤ 4 ∧ J i ≤ H i ∧ L i ≤ H i)
    (sk : ∑ i ∈ D, K i ≤ 4) (sj : ∑ i ∈ D, J i ≤ 8)
    (sl : ∑ i ∈ D, L i ≤ 8) (sh : ∑ i ∈ D, H i ≤ 12) :
    ∃ b ∈ D, ∃ c ∈ D, c ≠ b ∧ H b ≤ H c ∧ H b + H c ≤ 6 ∧
      K b + K c ≤ 2 ∧ J b + J c ≤ 5 ∧ L b + L c ≤ 5 := by
  obtain ⟨b,hb,alt⟩ : ∃ b ∈ D, H b ≤ 2 ∨ ((∀ i ∈ D, 3 ≤ H i) ∧ (∀ i ∈ D, K b ≤ K i)) := by
    by_cases small : ∃ i ∈ D, H i ≤ 2
    · obtain ⟨i,m,l⟩ := small
      exact ⟨i,m,.inl l⟩
    push Not at small
    obtain ⟨i,m,l⟩ := Finset.exists_min_image D K (Finset.card_pos.mp (by omega))
    exact ⟨i,m,.inr ⟨small,l⟩⟩
  have card : 2 < (D.erase b).card := by rw [Finset.card_erase_of_mem hb,sz]; decide
  obtain ⟨a,ma,c,mc,d,md,ac,ad,cd⟩ := Finset.two_lt_card.mp card
  obtain ⟨ab,ha⟩ := Finset.mem_erase.mp ma
  obtain ⟨cb,hc⟩ := Finset.mem_erase.mp mc
  obtain ⟨db,hd⟩ := Finset.mem_erase.mp md
  have split (F : Color → Nat) : ∑ i ∈ D, F i = F b + F a + F c + F d := by
    have e : D = {b,a,c,d} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht; grind
      simp [sz,ab.symm,cb.symm,db.symm,ac,ad,cd]
    rw [e]; simp [ab.symm,cb.symm,db.symm,ac,ad,cd,Nat.add_assoc]
  rw [split] at sk sj sl sh
  obtain ⟨kb,jb,lb,_,jb',lb'⟩ := bounds b hb
  obtain ⟨ka,ja,la,ua,_⟩ := bounds a ha
  obtain ⟨kc,jc,lc,uc,_⟩ := bounds c hc
  obtain ⟨kd,jd,ld,ud,_⟩ := bounds d hd
  obtain ⟨i,hi,ib,hh,hk,hj,hl⟩ : ∃ i ∈ D, i ≠ b ∧ H b + H i ≤ 6 ∧
      K b + K i ≤ 2 ∧ J b + J i ≤ 5 ∧ L b + L i ≤ 5 := by
    rcases alt with few|⟨all,min⟩
    · rcases (show K b + K a ≤ 2 ∨ K b + K c ≤ 2 ∨ K b + K d ≤ 2 by omega) with ok|ok|ok
      · exact ⟨a,ha,ab,by omega,ok,by omega,by omega⟩
      · exact ⟨c,hc,cb,by omega,ok,by omega,by omega⟩
      exact ⟨d,hd,db,by omega,ok,by omega,by omega⟩
    have B := all b hb
    have A := all a ha
    have C := all c hc
    have E := all d hd
    have U := min a ha
    have V := min c hc
    have W := min d hd
    have line : K b + K a ≤ 2 ∧ K b + K c ≤ 2 ∧ K b + K d ≤ 2 := by omega
    rcases (show (J b + J a ≤ 5 ∧ L b + L a ≤ 5) ∨ (J b + J c ≤ 5 ∧ L b + L c ≤ 5) ∨
        (J b + J d ≤ 5 ∧ L b + L d ≤ 5) by omega) with ok|ok|ok
    · exact ⟨a,ha,ab,by omega,line.1,ok⟩
    · exact ⟨c,hc,cb,by omega,line.2.1,ok⟩
    exact ⟨d,hd,db,by omega,line.2.2,ok⟩
  rcases le_total (H b) (H i) with le|le
  · exact ⟨b,hb,i,hi,ib,le,hh,hk,hj,hl⟩
  exact ⟨i,hi,b,hb,ib.symm,le,by omega,by omega,by omega,by omega⟩

end Rota.Fifteen.Repair
