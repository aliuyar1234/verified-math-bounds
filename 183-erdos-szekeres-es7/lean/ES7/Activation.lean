import ES7.Catalogue

noncomputable section
namespace ES7.Window
open Finset Frame
variable (D : Window) {a b d : ℝ}

theorem triple_min :
    ∃ a ∈ D.W, ∃ b ∈ D.W, ∃ d ∈ D.W, a < b ∧ b < d ∧
      (∀ i ∈ D.W, a ≤ i) ∧ (∀ i ∈ D.W, i < b → i = a) ∧
      ∀ i ∈ D.W, i < d → i = a ∨ i = b := by
  obtain ⟨a,ha,ma⟩ := exists_min_image D.W id ⟨D.x,D.last⟩
  have sz := D.size
  obtain ⟨b,hb,ab,mb⟩ := second ha (by omega) ma
  have sz' : ((D.W.erase a).erase b).card = 22 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.ne',hb⟩),card_erase_of_mem ha,sz]
  obtain ⟨d,hd,md⟩ := exists_min_image ((D.W.erase a).erase b) id (card_pos.mp (by omega))
  obtain ⟨db,hd'⟩ := mem_erase.mp hd
  obtain ⟨da,hw⟩ := mem_erase.mp hd'
  refine ⟨a,ha,b,hb,d,hw,ab,(mb d hw da).lt_of_ne db.symm,ma,?_,?_⟩
  · intro i hi ib
    exact Classical.byContradiction fun ne => ib.not_ge (mb i hi ne)
  intro i hi lt
  by_contra! h
  exact lt.not_ge (md i (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hi⟩⟩))

private theorem first_name (ha : a ∈ D.W) (ma : ∀ i ∈ D.W, a ≤ i) :
    D.index a = 0 := by
  refine D.index_eq ha ⟨by decide,?_⟩
  intro r hr
  have hz : D.col a r = 0 := by
    by_contra! h
    obtain ⟨i,hi,lt,_⟩ := ((D.col_spec ha r).2 0).mpr (Nat.pos_of_ne_zero h)
    exact lt.not_ge (ma i hi)
  rw [hz]
  exact (show ∀ j : Fin 4, 0 = column 0 j by decide +kernel) ⟨r,hr⟩

private theorem second_name (ha : a ∈ D.W) (hb : b ∈ D.W) (ab : a < b)
    (ma : ∀ i ∈ D.W, a ≤ i) (mb : ∀ i ∈ D.W, i < b → i = a) :
    D.index b = 1 := by
  have none : ∀ c n, D.F.inc D.core c n a b → n = 0 := by
    intro c n h
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨i,hi,ia,_⟩ := h
      exact (ia.not_ge (ma i (D.core_early hi (ia.le.trans (D.mx _ ha))))).elim
  have cell : D.hit b 0 0 := ⟨a,ha,ab,inc.zero,inc.zero⟩
  have one := ((D.col_spec hb 0).2 0).mp cell
  refine D.index_eq hb ⟨by decide,?_⟩
  intro r hr
  have bound : ∀ s, s < D.col b r → r = 0 ∧ s = 0 := by
    intro s h
    obtain ⟨i,hi,ib,u,v⟩ := ((D.col_spec hb r).2 s).mpr h
    rw [mb i hi ib] at u v
    exact ⟨none _ _ u,none _ _ v⟩
  have eq : column 1 r = if r = 0 then 1 else 0 :=
    (show ∀ j : Fin 4, column 1 j = if j.val = 0 then 1 else 0 by decide +kernel) ⟨r,hr⟩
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
    have jw := D.core_early hj ((ji.trans id).le.trans (D.mx _ hd))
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
      exact (ka.not_ge (ma k (D.core_early hk (ka.le.trans (D.mx _ ha))))).elim

theorem initial : 0 ∈ D.names ∧ 1 ∈ D.names ∧ (2 ∈ D.names ∨ 3 ∈ D.names) := by
  obtain ⟨a,ha,b,hb,d,hd,ab,bd,ma,mb,md⟩ := D.triple_min
  refine ⟨mem_image.mpr ⟨a,ha,D.first_name ha ma⟩,mem_image.mpr ⟨b,hb,D.second_name ha hb ab ma mb⟩,?_⟩
  have d0 := D.index_ne ha hd (ab.trans bd)
  have d1 := D.index_ne hb hd bd
  rw [D.first_name ha ma] at d0
  rw [D.second_name ha hb ab ma mb] at d1
  have calcIdx := D.fits hd
  have htable : ∀ i : Fin 35, i.val ≠ 0 → i.val ≠ 1 → column i 0 ≤ 2 →
      column i 1 ≤ 1 → column i 2 = 0 → column i 3 = 0 →
      (column i 0 ≤ 1 ∨ column i 1 = 0) → i.val = 2 ∨ i.val = 3 := by decide +kernel
  have choice : ∃ c, D.F.turn c a b d :=
    (turn_cases D.gp D.c (D.bal.1 (D.sub ha)) (D.bal.1 (D.sub hb)) (D.bal.1 (D.sub hd))
      ab bd).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨c,t⟩ := choice
  have bounds : ∀ r s, s < D.col d r →
      (r = 0 ∨ (r = 1 ∧ D.c = c)) ∧ (s = 0 ∨ (s = 1 ∧ (!D.c) = c)) := by
    intro r s hs
    obtain ⟨i,hi,id,u,v⟩ := ((D.col_spec hd r).2 s).mpr hs
    exact ⟨D.third_cells ha hb hd ab bd ma md c t i hi id _ _ u,
      D.third_cells ha hb hd ab bd ma md c t i hi id _ _ v⟩
  have h2 := bounds 2 0
  have h3 := bounds 3 0
  have h0 := bounds 0 2
  have h1 := bounds 1 1
  have h01 := bounds 0 1
  have h10 := bounds 1 0
  have ne : (!D.c) ≠ D.c := by cases D.c <;> decide
  have idx : D.index d = 2 ∨ D.index d = 3 := by
    apply htable ⟨_,calcIdx.1⟩ d0.symm d1.symm
    · change column (D.index d) 0 ≤ 2
      rw [← calcIdx.2 0 (by decide)]
      omega
    · change column (D.index d) 1 ≤ 1
      rw [← calcIdx.2 1 (by decide)]
      by_contra! h
      exact ne (((h1 h).2.resolve_left (by decide)).2.trans ((h1 h).1.resolve_left (by decide)).2.symm)
    · change column (D.index d) 2 = 0
      rw [← calcIdx.2 2 (by decide)]
      omega
    · change column (D.index d) 3 = 0
      rw [← calcIdx.2 3 (by decide)]
      omega
    change column (D.index d) 0 ≤ 1 ∨ column (D.index d) 1 = 0
    rw [← calcIdx.2 0 (by decide),← calcIdx.2 1 (by decide)]
    by_contra! h
    exact ne (((h01 h.1).2.resolve_left (by decide)).2.trans
      ((h10 (by omega)).1.resolve_left (by decide)).2.symm)
  exact idx.imp (fun e => mem_image.mpr ⟨d,hd,e⟩) (fun e => mem_image.mpr ⟨d,hd,e⟩)

end ES7.Window
