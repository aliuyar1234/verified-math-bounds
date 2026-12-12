import ES7.Segment

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k : ℕ} (D : Contact β n)

def label (i j x y : ℕ) :=
  D.I true i j x ∧ D.I false i j y ∧ ¬ D.I true i j (x+1) ∧ ¬ D.I false i j (y+1)

abbrev left (n i : ℕ) : Prop := n+20 ≤ i ∧ i < n+25
abbrev right (β : Bool) (n i : ℕ) : Prop := n+19+lastIdx β < i

abbrev allowed (β : Bool) (n i j x y : ℕ) :=
  x < 5 ∧ y < 4 ∧
  (j < 20 → x < 3 ∧ y < lowColumn j x) ∧
  (j < n+20 → x < 4 ∧ y < 3) ∧
  (special β n j → y < 3) ∧
  (20 ≤ i → j < n+20 → 0 < y) ∧
  (i < 20 → (x < 3 → lowColumn i x ≤ y) ∧ (0 < x → x ≤ 3 ∧ 0 < lowColumn i (x-1)) ∧ y ≤ lowColumn i 0) ∧
  (special β n i → 0 < y) ∧
  (left n i → left n j → i-(n+19) ≤ x ∧ x < j-(n+19)) ∧
  (right β n i → right β n j → i-(n+19+lastIdx β) ≤ x ∧ x < j-(n+19+lastIdx β)) ∧
  (i = n+19+lastIdx β → x < j-(n+19+lastIdx β))

theorem topI (c : Bool) (i j : ℕ) (u : D.I c i j (if c then 5 else 4)) : False := by
  obtain ⟨g,u⟩ := u
  have h := (u.witness D.coreQ (D.mem g.1) (D.mem g.2.1) g.2.2).1.has
  cases c
  · exact no_six_cap D.avoid D.coreQ h
  exact no_seven D.avoid D.coreQ h

theorem hasLabel (i j : ℕ) (g : D.live i j) :
    ∃ x < 5, ∃ y < 4, D.label i j x y := by
  obtain ⟨x,hx,u,v⟩ := Threshold.last (D.topI true i j) (D.baseI true i j g) (D.downI true i j)
  obtain ⟨y,hy,s,t⟩ := Threshold.last (D.topI false i j) (D.baseI false i j g) (D.downI false i j)
  exact ⟨x,hx,y,hy,u,s,v,t⟩

theorem rank_iff (c : Bool) (i j x y r : ℕ) (h : D.label i j x y) :
    D.I c i j r ↔ r ≤ (if c then x else y) := by
  obtain ⟨_,spec⟩ := Threshold.exact_stop (D.topI c i j) (D.downI c i j)
  rw [spec]
  cases c
  · have a := (spec _).mp h.2.1
    have b := mt (spec _).mpr h.2.2.2
    simp only [Bool.false_eq_true,ite_false]
    omega
  have a := (spec _).mp h.1
  have b := mt (spec _).mpr h.2.2.1
  simp only [ite_true]
  omega

theorem on_segment (i j x y : ℕ) (h : D.label i j x y)
    (r : ℕ) (start : r = 0 ∨ r = lastIdx β)
    (lo : n+19+r < i) (hi : j ≤ n+24+r) :
    i-(n+19+r) ≤ x ∧ x < j-(n+19+r) := by
  have g := h.1.1
  have ij := D.succ g (by omega)
  have s := D.seg r start
  let a := i-(n+19+r)
  let b := j-(n+19+r)
  have ab : a < b := by unfold a b; omega
  have hb : b ≤ 5 := by unfold b; omega
  have pi : D.p i = D.q (r+a) := by rw [D.tailEq (by omega)]; congr 1; unfold a; omega
  have pj : D.p j = D.q (r+b) := by rw [D.tailEq (by omega)]; congr 1; unfold b; omega
  refine ⟨(D.rank_iff true i j x y a h).mp ⟨g,?_⟩,s.upper D.avoid D.coreQ ab hb ?_⟩
  · rw [pi,pj]
    exact s.incoming ab hb
  rw [← pi,← pj]
  exact h.1.2

theorem low_source (i j x y : ℕ) (h : D.label i j x y) (li : i < 20) :
    (x < 3 → lowColumn i x ≤ y) ∧ (0 < x → x ≤ 3 ∧ 0 < lowColumn i (x-1)) ∧ y ≤ lowColumn i 0 := by
  have g := h.1.1
  have il := D.low_mem g.1 li
  have iw := D.lowW il
  have col := (D.fits il).2
  rw [D.low_idx g.1 li] at col
  refine ⟨?_,?_,?_⟩
  · intro hx
    by_contra! hlt
    rw [← col x hx,← (D.col_spec iw x).2] at hlt
    obtain ⟨u,uw,ui,p,q⟩ := hlt
    rcases turn_cases D.gp true (D.WQ uw) (D.inQ g.1) (D.inQ g.2.1) ui g.2.2 with t | t
    · exact h.2.2.1 ⟨g,p.next (D.Wcore uw) ui t⟩
    exact h.2.2.2 ⟨g,q.next (D.Wcore uw) ui t⟩
  · intro hx
    cases x with
    | zero => omega
    | succ x =>
      obtain ⟨u,hu,ui,_,up⟩ := h.1.2
      have hh : D.hit (D.p i) x 0 := ⟨u,D.coreBefore hu iw ui,ui,up,inc.zero⟩
      have lt := (D.cell_bounds il hh).1
      refine ⟨by omega,?_⟩
      change 0 < lowColumn i x
      rw [← col x lt]
      exact ((D.col_spec iw x).2 0).mp hh
  cases y with
  | zero => omega
  | succ y =>
    obtain ⟨u,hu,ui,_,up⟩ := h.2.1.2
    rw [← col _ (by decide)]
    exact ((D.col_spec iw 0).2 y).mp ⟨u,D.coreBefore hu iw ui,ui,inc.zero,up⟩

theorem valid (i j x y : ℕ) (h : D.label i j x y) : allowed β n i j x y := by
  have g := h.1.1
  have noX (r : ℕ) (no : ¬ D.F.inc D.core true r (D.p i) (D.p j)) : x < r := by
    by_contra! e
    exact no ((D.rank_iff true i j x y r h).mpr e).2
  have noY (r : ℕ) (no : ¬ D.F.inc D.core false r (D.p i) (D.p j)) : y < r := by
    by_contra! e
    exact no ((D.rank_iff false i j x y r h).mpr e).2
  have xy : x < 5 := noX 5 (fun t => D.topI true i j ⟨g,t⟩)
  have yy : y < 4 := noY 4 (fun t => D.topI false i j ⟨g,t⟩)
  refine ⟨xy,yy,?_,?_,?_,?_,D.low_source i j x y h,?_,?_,?_,?_⟩
  · intro lj
    have jl := D.low_mem g.2.1 lj
    have jw := D.lowW jl
    have iw := D.W_mem g.1 (D.prev g (by omega))
    have xr := noX 3 (D.no_high iw jl g.2.2)
    have val := ((D.col_spec jw x).2 y).mp ⟨D.p i,iw,g.2.2,h.1.2,h.2.1.2⟩
    rw [(D.fits jl).2 x xr,D.low_idx g.2.1 lj] at val
    exact ⟨xr,val⟩
  · intro lj
    have iw := D.W_mem g.1 (D.prev g lj)
    have jw := D.W_mem g.2.1 lj
    exact ⟨noX 4 (D.no_r4 iw jw g.2.2),noY 3 (D.no_three iw jw g.2.2)⟩
  · intro sj
    apply noY 3
    intro inc'
    exact D.w.no_cap_end D.gp D.avoid _ (D.inR g.2.1 (specialRed sj))
      ((inc'.witness D.coreQ (D.mem g.1) (D.mem g.2.1) g.2.2).1.mono D.coreQ)
  · intro hi hj
    exact (D.rank_iff false i j x y 1 h).mp ⟨g,D.high_edge hi g hj⟩
  · intro si
    exact (D.rank_iff false i j x y 1 h).mp (D.specialCap g si)
  · intro il jl
    have ⟨_,_⟩ := il
    have ⟨_,_⟩ := jl
    exact D.on_segment _ _ _ _ h 0 (.inl rfl) (by omega) (by omega)
  · intro ir _
    have jr := D.range g.2.1
    exact D.on_segment _ _ _ _ h (lastIdx β) (.inr rfl) ir jr
  intro eq
  have b := lim (β := β)
  have ij := D.succ g (by omega)
  have jr := D.range g.2.1
  have s := D.seg (lastIdx β) (.inr rfl)
  apply s.upper D.avoid D.coreQ (i := 0) (by omega) (by omega)
  have t := h.1.2
  rw [D.tailEq (by omega : n+20 ≤ i), D.tailEq (by omega : n+20 ≤ j),
    show i-(n+19) = lastIdx β+0 by omega,
    show j-(n+19) = lastIdx β + (j-(n+19+lastIdx β)) by omega] at t
  exact t

end ES7.Contact
