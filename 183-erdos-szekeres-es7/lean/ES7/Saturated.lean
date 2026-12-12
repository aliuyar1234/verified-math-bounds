import ES7.Edges

/-! When all twenty low names occur, the last ordinary point must be high. -/
noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k : ℕ} (D : Contact β n)

private theorem full (cnt : ordinary β - n = 20) : D.names = Finset.range 20 := by
  apply eq_of_subset_of_card_le (fun _ h => mem_range.mpr (D.below h))
  rw [card_range,D.names_card,cnt]

private theorem forcedLow (cnt : ordinary β - n = 20) (i j : ℕ)
    (g : decide (i < j ∧ j < 20 ∧ lowColumn i 0 ≤ lowColumn j 0 ∧
      lowColumn i 1 ≤ lowColumn j 1 ∧ lowColumn i 2 ≤ lowColumn j 2) = true) :
    D.live i j := by
  obtain ⟨ij,hj,h⟩ := of_decide_eq_true g
  have act : ∀ t, t < 20 → D.active t :=
    fun t ht => .inl (by rw [D.full cnt]; exact mem_range.mpr ht)
  exact ⟨act i (by omega),act j hj,D.forced i j (decide_eq_true ⟨ij,.inr (.inl ⟨hj,h⟩)⟩)
    (act i (by omega)) (act j hj)⟩

private theorem fixedLabel (c : Bool) (i j : ℕ) (g : D.live i j)
    (t : decide (i < 20 ∧ j < 20 ∧ ∀ x y : Fin 3,
      lowColumn i x ≤ y.val → y.val < lowColumn j x → 2 ≤ (if c then x.val else y.val)) = true) :
    D.I c i j 2 := by
  obtain ⟨li,lj,check⟩ := of_decide_eq_true t
  obtain ⟨x,_,y,_,h⟩ := D.hasLabel _ _ g
  obtain ⟨_,_,a,b,_,_,f,_⟩ := D.valid i j x y h
  have hx := (a lj).1
  have hy := (b (by omega)).2
  exact (D.rank_iff c i j x y 2 h).mpr (check ⟨x,hx⟩ ⟨y,hy⟩ ((f li).1 hx) (a lj).2)

private theorem lowOpp (c : Bool) (i j k : ℕ) (e : D.I c i j 2) (f : D.live j k)
    (lk : k < 20) : D.F.turn (!c) (D.p i) (D.p j) (D.p k) := by
  rcases turn_cases D.gp c (D.inQ e.1.1) (D.inQ f.1) (D.inQ f.2.1) e.1.2.2 f.2.2 with pos | neg
  · have u := e.2.next (D.mem e.1.1) e.1.2.2 pos
    have kl := D.low_mem f.2.1 lk
    have jw := D.W_mem f.1 (D.prev f (by omega))
    cases c
    · exact (D.no_three jw (D.lowW kl) f.2.2 u).elim
    exact (D.no_high jw kl f.2.2 u).elim
  exact neg

set_option maxHeartbeats 1000000 in
private theorem saturated (cnt : ordinary β - n = 20) (eq : D.p 19 = D.q 0) : False := by
  have ab := D.forcedLow cnt 8 10 (by decide)
  have bc := D.forcedLow cnt 10 13 (by decide)
  have cv := D.forcedLow cnt 13 19 (by decide)
  have ah := D.forcedLow cnt 8 12 (by decide)
  have hd := D.forcedLow cnt 12 15 (by decide)
  have de := D.forcedLow cnt 15 17 (by decide)
  have ef := D.forcedLow cnt 17 18 (by decide)
  have fv := D.forcedLow cnt 18 19 (by decide)
  have abc := D.lowOpp true 8 10 13 (D.fixedLabel true 8 10 ab (by decide)) bc (by decide)
  have bcv := D.lowOpp true 10 13 19 (D.fixedLabel true 10 13 bc (by decide)) cv (by decide)
  have def' := D.lowOpp true 15 17 18 (D.fixedLabel true 15 17 de (by decide)) ef (by decide)
  have efv := D.lowOpp true 17 18 19 (D.fixedLabel true 17 18 ef (by decide)) fv (by decide)
  have ahd := D.lowOpp false 8 12 15 (D.fixedLabel false 8 12 ah (by decide)) hd (by decide)
  have hd' := D.fixedLabel false 12 15 hd (by decide)
  have fv' := D.fixedLabel true 18 19 fv (by decide)
  have seg := D.seg 0 (.inl rfl)
  have qm (i : ℕ) (h : i ≤ 5) : D.q i ∈ D.core := D.qMem (by omega)
  have qq (i : ℕ) (h : i ≤ 5) : D.q i ∈ D.F.Q := D.coreQ (qm i h)
  have lt (i j : ℕ) (l : i < j) (h : j ≤ 5) : D.q i < D.q j := D.mono _ _ l (by omega)
  have cup (i j k : ℕ) (l : i < j) (m : j < k) (h : k ≤ 5) :
      D.F.turn true (D.q i) (D.q j) (D.q k) :=
    D.cups _ _ _ l m (by omega) (.inl h)
  have v1 := eq.trans_lt (lt 0 1 (by decide) (by decide))
  have v3 := eq.trans_lt (lt 0 3 (by decide) (by decide))
  have cv1 : D.F.turn false (D.p 13) (D.p 19) (D.q 1) := by
    rcases turn_cases D.gp true (D.inQ cv.1) (D.inQ cv.2.1) (qq 1 (by decide)) cv.2.2 v1 with u | t
    · have h := inc.next inc.zero (D.mem cv.1) cv.2.2 u
      rw [eq] at h
      have hh := glue h (seg.outgoing (i := 0) (j := 1) (by decide) (by decide)) D.coreQ
        (qm 0 (by decide)) (qm 1 (by decide)) (lt 0 1 (by decide) (by decide))
      exact (no_seven D.avoid D.coreQ hh).elim
    exact t
  have fv3 : D.F.turn false (D.p 18) (D.p 19) (D.q 3) := by
    rcases turn_cases D.gp true (D.inQ fv.1) (D.inQ fv.2.1) (qq 3 (by decide)) fv.2.2 v3 with u | t
    · have h := fv'.2.next (D.mem fv.1) fv.2.2 u
      rw [eq] at h
      have v := h.next (qm 0 (by decide)) (lt 0 3 (by decide) (by decide)) (cup 0 3 4 (by decide) (by decide) (by decide))
      have hh := v.next (qm 3 (by decide)) (lt 3 4 (by decide) (by decide)) (cup 3 4 5 (by decide) (by decide) (by decide))
      exact (no_seven D.avoid D.coreQ (hh.witness D.coreQ (qm 4 (by decide)) (qm 5 (by decide))
        (lt 4 5 (by decide) (by decide))).1.has).elim
    exact t
  have d1 := (D.trans _ _ _ de (D.trans _ _ _ ef fv)).2.2
  have dq : D.p 15 < D.q 1 := lt_trans d1 v1
  have hd1 : D.F.turn false (D.p 12) (D.p 15) (D.q 1) := by
    rcases turn_cases D.gp true (D.inQ hd.1) (D.inQ hd.2.1) (qq 1 (by decide)) hd.2.2 dq with u | t
    · exact (clash54 D.avoid
        (show D.F.Path5 false (D.p 8) (D.p 10) (D.p 13) (D.p 19) (D.q 1) from
          ⟨D.inQ ab.1,D.inQ bc.1,D.inQ cv.1,D.inQ cv.2.1,qq 1 (by decide),ab.2.2,bc.2.2,cv.2.2,v1,abc,bcv,cv1⟩)
        (show D.F.Path4 true (D.p 8) (D.p 12) (D.p 15) (D.q 1) from
          ⟨D.inQ ah.1,D.inQ hd.1,D.inQ hd.2.1,qq 1 (by decide),ah.2.2,hd.2.2,dq,ahd,u⟩)).elim
    exact t
  have l12 := lt 1 2 (by decide) (by decide)
  have l23 := lt 2 3 (by decide) (by decide)
  have d12 : D.F.turn false (D.p 15) (D.q 1) (D.q 2) := by
    rcases turn_cases D.gp true (D.inQ de.1) (qq 1 (by decide)) (qq 2 (by decide)) dq l12 with u | t
    · exact (clash54 D.avoid
        (show D.F.Path5 false (D.p 15) (D.p 17) (D.p 18) (D.p 19) (D.q 3) from
          ⟨D.inQ de.1,D.inQ ef.1,D.inQ fv.1,D.inQ fv.2.1,qq 3 (by decide),de.2.2,ef.2.2,fv.2.2,v3,def',efv,fv3⟩)
        (show D.F.Path4 true (D.p 15) (D.q 1) (D.q 2) (D.q 3) from
          ⟨D.inQ de.1,qq 1 (by decide),qq 2 (by decide),qq 3 (by decide),dq,l12,l23,u,
           cup 1 2 3 (by decide) (by decide) (by decide)⟩)).elim
    exact t
  have fin := (hd'.2.next (D.mem hd.1) hd.2.2 hd1).next (D.mem hd.2.1) dq d12
  exact no_six_cap D.avoid D.coreQ (fin.witness D.coreQ (qm 1 (by decide)) (qm 2 (by decide)) l12).1.has

theorem noLowLast (i : ℕ) (g : decide (ordinary β - n = 20 ∧ i < 20) = true)
    (h : D.lastAt i) : False := by
  obtain ⟨cnt,hi⟩ := of_decide_eq_true g
  rcases (show i ≤ 19 by omega).eq_or_lt with rfl | lt
  · exact D.saturated cnt h.2.2
  have all : ∀ x : Fin 19, decide (x.val < 19 ∧ 19 < 20 ∧ lowColumn x 0 ≤ lowColumn 19 0 ∧
      lowColumn x 1 ≤ lowColumn 19 1 ∧ lowColumn x 2 ≤ lowColumn 19 2) = true := by decide +kernel
  exact D.lastNo i 19 (by apply decide_eq_true; omega) h (D.forcedLow cnt i 19 (all ⟨i,lt⟩))

end ES7.Contact
