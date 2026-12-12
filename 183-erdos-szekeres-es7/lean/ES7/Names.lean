import ES7.LowActivation

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n : ℕ} (D : Contact β n) {i j k : ℕ}

/-- The final rejected point has index n+19+lastIdx. -/
def active (i : ℕ) := i ∈ D.names ∨ 20 ≤ i ∧ i ≤ n+24+lastIdx β
def highPoint (i : ℕ) : ℝ :=
  if h : i-20 < n then (D.F.high D.W).orderEmbOfFin D.highSize ⟨i-20,h⟩ else D.q 0
def p (i : ℕ) := if i < 20 then D.owner i else
  if i < n+20 then D.highPoint i else D.q (i-(n+19))
def earlier (i j : ℕ) := D.p i < D.p j
def live (i j : ℕ) := D.active i ∧ D.active j ∧ D.earlier i j
def lastAt (i : ℕ) := D.active i ∧ i < n+20 ∧ D.p i = D.q 0

theorem lowActive (hi : D.active i) (li : i < 20) : i ∈ D.names :=
  hi.resolve_right (fun h => li.not_ge h.1)
theorem low_mem (hi : D.active i) (li : i < 20) : D.p i ∈ D.low := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.lowActive hi li)).1
theorem low_idx (hi : D.active i) (li : i < 20) : D.index (D.p i) = i := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.lowActive hi li)).2
theorem high_mem (lo : 20 ≤ i) (hi : i < n+20) : D.p i ∈ D.F.high D.W := by
  rw [p,ite_eq_right lo.not_gt,ite_eq_left hi,highPoint,dite_eq_left (by omega)]
  exact orderEmbOfFin_mem _ _ _
theorem high_lt (lo : 20 ≤ i) (ij : i < j) (hj : j < n+20) : D.p i < D.p j := by
  rw [p,ite_eq_right lo.not_gt,ite_eq_left (ij.trans hj),p,ite_eq_right (by omega),ite_eq_left hj,
    highPoint,highPoint,dite_eq_left (by omega),dite_eq_left (by omega)]
  apply ((D.F.high D.W).orderEmbOfFin D.highSize).strictMono
  show i - 20 < j - 20
  omega

theorem W_mem (hi : D.active i) (li : i < n+20) : D.p i ∈ D.W := by
  rcases lt_or_ge i 20 with l | l
  · exact D.lowW (D.low_mem hi l)
  exact (mem_high.mp (D.high_mem l li)).1

theorem W_onto {x : ℝ} (hx : x ∈ D.W) : ∃ i < n+20, D.active i ∧ D.p i = x := by
  by_cases hh : x ∈ D.F.high D.W
  · let f := (D.F.high D.W).orderEmbOfFin D.highSize
    have re : Set.range f = ↑(D.F.high D.W) := range_orderEmbOfFin _ _
    obtain ⟨j,hj⟩ := (show x ∈ Set.range f from re.symm ▸ (show x ∈ (↑(D.F.high D.W) : Set ℝ) from hh))
    refine ⟨j.val+20,by omega,.inr ⟨by omega,by omega⟩,?_⟩
    rw [p,ite_eq_right (by omega),ite_eq_left (by omega),highPoint,dite_eq_left (by omega),← hj]
    exact congrArg f (Fin.ext (by simp))
  have hl : x ∈ D.low := mem_sdiff.mpr ⟨hx,hh⟩
  have bi := (D.fits hl).1
  refine ⟨D.index x,by omega,.inl (mem_image_of_mem _ hl),?_⟩
  rw [p,ite_eq_left bi,D.identify hl]

theorem tailEq (lo : n+20 ≤ i) : D.p i = D.q (i-(n+19)) := by
  rw [p,ite_eq_right (by omega),ite_eq_right lo.not_gt]

theorem qEq (lo : 1 ≤ i) : D.p (n+19+i) = D.q i := by
  rw [D.tailEq (by omega),Nat.add_sub_cancel_left]

theorem range (hi : D.active i) : i ≤ n+24+lastIdx β :=
  hi.elim (fun h => by have := D.below h; omega) (·.2)

theorem later (hi : D.active i) (lo : n+20 ≤ i) : D.q 0 < D.p i := by
  have b := D.range hi
  rw [D.tailEq lo]
  exact D.mono _ _ (by omega) (by omega)

theorem mem (hi : D.active i) : D.p i ∈ D.core := by
  rcases lt_or_ge i (n+20) with lt | ge
  · exact D.Wcore (D.W_mem hi lt)
  have h := D.range hi
  rw [D.tailEq ge]
  exact D.qMem (by omega)

theorem inQ (hi : D.active i) : D.p i ∈ D.F.Q := D.coreQ (D.mem hi)

theorem onto {x : ℝ} (hx : x ∈ D.core) :
    ∃ i < n+25+lastIdx β, D.active i ∧ D.p i = x := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,hi,ha,hp⟩ := D.W_onto h
    exact ⟨i,by omega,ha,hp⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have jb := mem_range.mp hj
  by_cases j0 : j = 0
  · subst j
    obtain ⟨i,hi,ha,hp⟩ := D.W_onto D.last
    exact ⟨i,by omega,ha,hp⟩
  exact ⟨n+19+j,by omega,.inr ⟨by omega,by omega⟩,D.qEq (by omega)⟩

theorem tail_lt (lo : n+20 ≤ i) (ij : i < j) (hj : D.active j) : D.p i < D.p j := by
  have h := D.range hj
  rw [D.tailEq lo,D.tailEq (by omega)]
  exact D.mono _ _ (by omega) (by omega)

theorem early_late (hi : D.active i) (hj : D.active j) (ij : i < j) (lj : n+20 ≤ j) :
    D.p i < D.p j := by
  rcases lt_or_ge i (n+20) with h | h
  · exact (D.mx _ (D.W_mem hi h)).trans_lt (D.later hj lj)
  exact D.tail_lt h ij hj

theorem inj (hi : D.active i) (hj : D.active j) (eq : D.p i = D.p j) : i = j := by
  have one : ∀ i j, D.active i → D.active j → i < j → D.p i ≠ D.p j := by
    intro i j ai aj ij h
    by_cases lj : n+20 ≤ j
    · exact (D.early_late ai aj ij lj).ne h
    by_cases li : 20 ≤ i
    · exact (D.high_lt li ij (by omega)).ne h
    have lowI := D.low_mem ai (by omega)
    by_cases jm : 20 ≤ j
    · exact (mem_sdiff.mp lowI).2 (h.symm ▸ D.high_mem jm (by omega))
    exact ij.ne ((D.low_idx ai (by omega)).symm.trans ((congrArg D.index h).trans (D.low_idx aj (by omega))))
  exact le_antisymm (le_of_not_gt fun h => one _ _ hj hi h eq.symm)
    (le_of_not_gt fun h => one _ _ hi hj h eq)

theorem prev (g : D.live i j) (lj : j < n+20) : i < n+20 := by
  by_contra! h
  exact (D.early_late g.2.1 g.1 (by omega) h).not_ge (le_of_lt g.2.2)

theorem succ (g : D.live i j) (li : n+20 ≤ i) : i < j := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact lt
  · exact (lt_irrefl _ g.2.2).elim
  exact (D.early_late g.2.1 g.1 gt li).not_ge (le_of_lt g.2.2) |>.elim

theorem suffix (_h : D.active i) (l : n+20 ≤ i) (u : i ≤ n+19+lastIdx β)
    (li : n+25 ≤ i) : D.p i ∈ D.R := by
  rw [D.tailEq l]
  exact D.rejected _ (by omega) (by omega)

theorem inR (hi : D.active i) (r : i < n+20 ∨ n+25 ≤ i ∧ i ≤ n+19+lastIdx β) :
    D.p i ∈ D.R := by
  rcases r with r | ⟨a,b⟩
  · exact D.sub (D.W_mem hi r)
  exact D.suffix hi (by omega) b a

theorem inK (hi : D.active i) (r : (n+20 ≤ i ∧ i < n+25) ∨ n+19+lastIdx β < i) :
    D.p i ∈ D.K := by
  have b := lim (β := β)
  have le := D.range hi
  rw [D.tailEq (by omega)]
  exact D.kept _ (by omega)

theorem high_edge (li : 20 ≤ i) (g : D.live i j) (lj : j < n+20) :
    D.F.inc D.core false 1 (D.p i) (D.p j) :=
  (high_cap D.gp D.WQ D.no (D.high_mem li (D.prev g lj)) (D.W_mem g.2.1 lj) g.2.2).widen D.Wcore

theorem forced (i j : ℕ) (g : decide (i < j ∧ (n+20 ≤ j ∨
    (j < 20 ∧ lowColumn i 0 ≤ lowColumn j 0 ∧ lowColumn i 1 ≤ lowColumn j 1 ∧ lowColumn i 2 ≤ lowColumn j 2) ∨
    (20 ≤ j ∧ (20 ≤ i ∨ lowColumn i 0 ≤ 1)))) = true)
    (hi : D.active i) (hj : D.active j) : D.earlier i j := by
  obtain ⟨ij,h⟩ := of_decide_eq_true g
  rcases lt_or_ge j (n+20) with lj | lj
  · rcases h.resolve_left lj.not_ge with ⟨l,a,b,c⟩ | ⟨h',e⟩
    · have li := ij.trans l
      rw [earlier,p,ite_eq_left li,p,ite_eq_left l]
      refine D.inclusion (D.lowActive hi li) (D.lowActive hj l) ij.ne ?_
      intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr' with rfl | rfl | rfl <;> assumption
    rcases lt_or_ge i 20 with li | li
    · by_contra hn
      have ji : D.live j i := ⟨hj,hi,(le_of_not_gt hn).lt_of_ne (fun h => ij.ne (D.inj hi hj h.symm))⟩
      have rank := D.high_edge h' ji (by omega)
      have iw := D.W_mem hi (by omega)
      have hit : D.hit (D.p i) 0 1 := ⟨D.p j,D.W_mem hj lj,ji.2.2,inc.zero,rank⟩
      have lt := ((D.col_spec iw 0).2 1).mp hit
      rw [(D.fits (D.low_mem hi li)).2 _ (by decide),D.low_idx hi li] at lt
      exact lt.not_ge (e.resolve_left li.not_ge)
    exact D.high_lt li ij lj
  exact D.early_late hi hj ij lj

end ES7.Contact
