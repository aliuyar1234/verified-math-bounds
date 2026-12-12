import ES7.LowCatalogue

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n : ℕ} (D : Contact β n) {a b d : ℝ}

theorem triple_min :
    ∃ a ∈ D.W, ∃ b ∈ D.W, ∃ d ∈ D.W, a < b ∧ b < d ∧
      (∀ i ∈ D.W, a ≤ i) ∧ (∀ i ∈ D.W, i < b → i = a) ∧
      ∀ i ∈ D.W, i < d → i = a ∨ i = b := by
  obtain ⟨a,ha,ma⟩ := exists_min_image D.W id ⟨(D.q 0),D.last⟩
  have sz : 21 ≤ D.W.card := by rw [D.size]; cases β <;> decide
  obtain ⟨b,hb,ab,mb⟩ := second ha (by omega) ma
  have sz' : ((D.W.erase a).erase b).card ≥ 19 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.ne',hb⟩),card_erase_of_mem ha]; omega
  obtain ⟨d,hd,md⟩ := exists_min_image ((D.W.erase a).erase b) id (card_pos.mp (by omega))
  obtain ⟨db,hd'⟩ := mem_erase.mp hd
  obtain ⟨da,hw⟩ := mem_erase.mp hd'
  refine ⟨a,ha,b,hb,d,hw,ab,(mb d hw da).lt_of_ne db.symm,ma,?_,?_⟩
  · intro i hi ib
    exact Classical.byContradiction fun ne => ib.not_ge (mb i hi ne)
  intro i hi lt
  by_contra! h
  exact lt.not_ge (md i (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hi⟩⟩))

private theorem first_name (ha : a ∈ D.low) (ma : ∀ i ∈ D.W, a ≤ i) :
    D.index a = 0 := by
  refine D.index_eq ha ⟨by decide,?_⟩
  intro r hr
  have hz : D.col a r = 0 := by
    by_contra! h
    obtain ⟨i,hi,lt,_⟩ := ((D.col_spec (D.lowW ha) r).2 0).mpr (Nat.pos_of_ne_zero h)
    exact lt.not_ge (ma i hi)
  rw [hz]
  exact (show ∀ j : Fin 3, 0 = lowColumn 0 j by decide +kernel) ⟨r,hr⟩

private theorem second_name (ha : a ∈ D.W) (hb : b ∈ D.low) (ab : a < b)
    (ma : ∀ i ∈ D.W, a ≤ i) (mb : ∀ i ∈ D.W, i < b → i = a) :
    D.index b = 1 := by
  have none : ∀ c n, D.F.inc D.core c n a b → n = 0 := by
    intro c n h
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨i,hi,ia,_⟩ := h
      exact (ia.not_ge (ma i (D.early hi (ia.le.trans (D.mx _ ha))))).elim
  have cell : D.hit b 0 0 := ⟨a,ha,ab,inc.zero,inc.zero⟩
  have one := ((D.col_spec (D.lowW hb) 0).2 0).mp cell
  refine D.index_eq hb ⟨by decide,?_⟩
  intro r hr
  have bound : ∀ s, s < D.col b r → r = 0 ∧ s = 0 := by
    intro s h
    obtain ⟨i,hi,ib,u,v⟩ := ((D.col_spec (D.lowW hb) r).2 s).mpr h
    rw [mb i hi ib] at u v
    exact ⟨none _ _ u,none _ _ v⟩
  have eq : lowColumn 1 r = if r = 0 then 1 else 0 :=
    (show ∀ j : Fin 3, lowColumn 1 j = if j.val = 0 then 1 else 0 by decide +kernel) ⟨r,hr⟩
  rw [eq]
  specialize bound (D.col b r - 1)
  split <;> subst_vars <;> omega

private theorem third_cells (ha : a ∈ D.W) (_hb : b ∈ D.W) (hd : d ∈ D.W)
    (_ab : a < b) (bd : b < d) (ma : ∀ i ∈ D.W, a ≤ i)
    (md : ∀ i ∈ D.W, i < d → i = a ∨ i = b) (c : Bool) (t : D.F.turn c a b d)
    (i : ℝ) (hi : i ∈ D.W) (id : i < d) (e : Bool) (r : ℕ)
    (u : D.F.inc D.core e r i d) : r = 0 ∨ (r = 1 ∧ e = c) := by
  cases r with
  | zero => exact .inl rfl
  | succ r =>
    obtain ⟨j,hj,ji,ti,v⟩ := u
    have jw := D.early hj ((ji.trans id).le.trans (D.mx _ hd))
    have ia : i ≠ a := (lt_of_le_of_lt (ma j jw) ji).ne'
    have ib := (md i hi id).resolve_left ia
    subst i
    have ja := (md j jw (ji.trans bd)).resolve_right ji.ne
    subst j
    have ec : e = c := by
      by_contra h
      have eq : e = !c := by cases e <;> cases c <;> simp_all
      exact t.flip (eq ▸ ti)
    cases r with
    | zero => exact .inr ⟨rfl,ec⟩
    | succ r =>
      obtain ⟨k,hk,ka,_⟩ := v
      exact (ka.not_ge (ma k (D.early hk (ka.le.trans (D.mx _ ha))))).elim

theorem initial : 0 ∈ D.names ∧ 1 ∈ D.names ∧ (2 ∈ D.names ∨ 3 ∈ D.names) := by
  obtain ⟨a,ha,b,hb,d,hd,ab,bd,ma,mb,md⟩ := D.triple_min
  have small : ∀ i ∈ D.W, i ≤ d → i ∈ D.low := by
    intro i hi le
    refine mem_sdiff.mpr ⟨hi,?_⟩
    intro h
    obtain ⟨U,hu,sz,_,_,mx⟩ := (mem_high.mp h).2
    have sub : U ⊆ ({a,b,d} : Finset ℝ) := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      rcases ((mx y hy).trans le).eq_or_lt with rfl | lt
      · exact .inr (.inr rfl)
      exact (md y (hu hy) lt).elim Or.inl (fun eq => .inr (.inl eq))
    have bound := card_le_card sub
    rw [card_insert_of_notMem (by simp [ab.ne,(ab.trans bd).ne]),card_pair bd.ne,sz] at bound
    omega
  have al := small a ha (ab.trans bd).le
  have bl := small b hb bd.le
  have dl := small d hd le_rfl
  refine ⟨mem_image.mpr ⟨a,al,D.first_name al ma⟩,mem_image.mpr ⟨b,bl,D.second_name ha bl ab ma mb⟩,?_⟩
  have d0 := D.index_ne al dl (ab.trans bd)
  have d1 := D.index_ne bl dl bd
  rw [D.first_name al ma] at d0
  rw [D.second_name ha bl ab ma mb] at d1
  have calcIdx := D.fits dl
  have htable : ∀ i : Fin 20, i.val ≠ 0 → i.val ≠ 1 → lowColumn i 0 ≤ 2 →
      lowColumn i 1 ≤ 1 → lowColumn i 2 = 0 →
      (lowColumn i 0 ≤ 1 ∨ lowColumn i 1 = 0) → i.val = 2 ∨ i.val = 3 := by decide +kernel
  have choice : ∃ c, D.F.turn c a b d :=
    (turn_cases D.gp true (D.w.sub (D.sub ha)) (D.w.sub (D.sub hb)) (D.w.sub (D.sub hd))
      ab bd).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨c,t⟩ := choice
  have bounds : ∀ r s, s < D.col d r →
      (r = 0 ∨ (r = 1 ∧ true = c)) ∧ (s = 0 ∨ (s = 1 ∧ (!true) = c)) := by
    intro r s hs
    obtain ⟨i,hi,id,u,v⟩ := ((D.col_spec hd r).2 s).mpr hs
    exact ⟨D.third_cells ha hb hd ab bd ma md c t i hi id _ _ u,
      D.third_cells ha hb hd ab bd ma md c t i hi id _ _ v⟩
  have h2 := bounds 2 0
  have h0 := bounds 0 2
  have h1 := bounds 1 1
  have h01 := bounds 0 1
  have h10 := bounds 1 0
  have ne : (!true) ≠ true := by decide
  have idx : D.index d = 2 ∨ D.index d = 3 := by
    apply htable ⟨_,calcIdx.1⟩ d0.symm d1.symm
    · change lowColumn (D.index d) 0 ≤ 2
      rw [← calcIdx.2 0 (by decide)]
      omega
    · change lowColumn (D.index d) 1 ≤ 1
      rw [← calcIdx.2 1 (by decide)]
      by_contra! h
      exact ne (((h1 h).2.resolve_left (by decide)).2.trans ((h1 h).1.resolve_left (by decide)).2.symm)
    · change lowColumn (D.index d) 2 = 0
      rw [← calcIdx.2 2 (by decide)]
      omega
    change lowColumn (D.index d) 0 ≤ 1 ∨ lowColumn (D.index d) 1 = 0
    rw [← calcIdx.2 0 (by decide),← calcIdx.2 1 (by decide)]
    by_contra! h
    exact ne (((h01 h.1).2.resolve_left (by decide)).2.trans
      ((h10 (by omega)).1.resolve_left (by decide)).2.symm)
  exact idx.imp (fun e => mem_image.mpr ⟨d,dl,e⟩) (fun e => mem_image.mpr ⟨d,dl,e⟩)

end ES7.Contact
