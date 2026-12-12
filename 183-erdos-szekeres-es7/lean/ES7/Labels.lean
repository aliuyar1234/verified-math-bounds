import ES7.BoardRules

noncomputable section
namespace ES7.Board
open Finset Frame
variable (D : Board)

def label (i j x y : ℕ) :=
  D.I true i j x ∧ D.I false i j y ∧ ¬ D.I true i j (x+1) ∧ ¬ D.I false i j (y+1)

abbrev allowed (i j x y : ℕ) :=
  x < 4 ∧ y < 4 ∧ (i < 35 → column i x ≤ y) ∧ (j < 35 → y < column j x)

theorem lX (i j x y : ℕ) (h : D.label i j x y) : D.I true i j x := h.1
theorem lY (i j x y : ℕ) (h : D.label i j x y) : D.I false i j y := h.2.1
theorem lNX (i j x y : ℕ) (h : D.label i j x y) : ¬ D.I true i j (x+1) := h.2.2.1
theorem lNY (i j x y : ℕ) (h : D.label i j x y) : ¬ D.I false i j (y+1) := h.2.2.2

theorem hasLabel (i j : ℕ) (g : D.live i j) :
    ∃ x < 4, ∃ y < 4, D.label i j x y := by
  obtain ⟨x,hx,u,v⟩ := Threshold.last (p := D.I true i j)
    (D.topI true i j) (D.baseI true i j g) (D.downI true i j)
  obtain ⟨y,hy,s,t⟩ := Threshold.last (p := D.I false i j)
    (D.topI false i j) (D.baseI false i j g) (D.downI false i j)
  exact ⟨x,hx,y,hy,u,s,v,t⟩

theorem valid (i j x y : ℕ) (h : D.label i j x y) : allowed i j x y := by
  have g := h.1.1
  have xx := Threshold.exact_stop (D.topI true i j) (D.downI true i j)
  have yy := Threshold.exact_stop (D.topI false i j) (D.downI false i j)
  have hx := ((xx.2 _).mp h.1).trans_le xx.1
  have hy := ((yy.2 _).mp h.2.1).trans_le yy.1
  refine ⟨hx,hy,?_,?_⟩
  · intro li
    by_contra! hlt
    have iw := D.low_mem g.1 li
    rw [← D.low_idx g.1 li,← (D.fits iw).2 x hx,← (D.col_spec iw x).2] at hlt
    obtain ⟨u,uw,ui,p,q⟩ := hlt
    rcases turn_cases D.gp D.c (D.bal.1 (D.sub uw)) (D.inQ g.1) (D.inQ g.2.1) ui g.2.2 with t | t
    · exact h.2.2.1 ⟨g,p.next (mem_union_left _ uw) ui t⟩
    exact h.2.2.2 ⟨g,q.next (mem_union_left _ uw) ui t⟩
  intro lj
  have jw := D.low_mem g.2.1 lj
  have val := ((D.col_spec jw x).2 y).mp ⟨D.p i,D.low_mem g.1 (D.prev g lj),
    g.2.2,h.1.2,h.2.1.2⟩
  rwa [(D.fits jw).2 x hx,D.low_idx g.2.1 lj] at val

theorem corner (j x y : ℕ) (g : decide (j < 35 ∧ x < 4 ∧ column j x = y+1 ∧
    (x+1 < 4 → column j (x+1) ≤ y)) = true) (hj : j ∈ D.names) :
    ∃ i < 35, D.label i j x y := by
  obtain ⟨lj,hx,e,bound⟩ := of_decide_eq_true g
  have jw := D.low_mem (.inl hj) lj
  have col := (D.fits jw).2
  rw [D.low_idx (.inl hj) lj] at col
  obtain ⟨u,uw,uj,p,q⟩ := ((D.col_spec jw x).2 y).mpr (by rw [col _ hx,e]; omega)
  have eq := D.at_index uw
  have l : D.live (D.index u) j := ⟨.inl (mem_image_of_mem _ uw),.inl hj,eq.trans_lt uj⟩
  refine ⟨_,(D.fits uw).1,⟨l,by rw [eq]; exact p⟩,⟨l,by rw [eq]; exact q⟩,?_,?_⟩
  · rintro ⟨_,v⟩
    rw [eq] at v
    have h : D.hit (D.p j) (x+1) y := ⟨u,uw,uj,v,q⟩
    have xr := (D.cell_bounds jw h).1
    have lt := ((D.col_spec jw (x+1)).2 _).mp h
    rw [col _ xr] at lt
    exact lt.not_ge (bound xr)
  rintro ⟨_,v⟩
  rw [eq] at v
  have lt := ((D.col_spec jw x).2 (y+1)).mp ⟨u,uw,uj,p,v⟩
  rw [col _ hx,e] at lt
  exact lt.false

theorem byLabel (i j : ℕ) (g : D.live i j)
    (f : ∀ x < 4, ∀ y < 4, D.label i j x y → False) : False := by
  obtain ⟨x,hx,y,hy,u⟩ := D.hasLabel i j g
  exact f x hx y hy u

theorem invalid (i j x y : ℕ) (g : decide (¬ allowed i j x y) = true)
    (h : D.label i j x y) : False :=
  of_decide_eq_true g (D.valid i j x y h)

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

/-- Domain-specific compression of a threshold to another threshold.
The zero and four extremes are the edge flag and falsity respectively. -/
theorem moveI (c : Bool) (i j r s : ℕ)
    (g : decide (∀ x y : Fin 4, allowed i j x y →
       r ≤ (if c then x.val else y.val) → s ≤ (if c then x.val else y.val)) = true)
    (u : D.I c i j r) : D.I c i j s := by
  obtain ⟨x,hx,y,hy,h⟩ := D.hasLabel i j u.1
  exact (D.rank_iff c i j x y s h).mpr
    (of_decide_eq_true g ⟨x,hx⟩ ⟨y,hy⟩ (D.valid _ _ _ _ h) ((D.rank_iff c i j x y r h).mp u))

theorem absent (i j : ℕ) (g : decide (∀ x y : Fin 4, ¬ allowed i j x y) = true)
    (l : D.live i j) : False := by
  obtain ⟨x,hx,y,hy,h⟩ := D.hasLabel i j l
  exact of_decide_eq_true g ⟨x,hx⟩ ⟨y,hy⟩ (D.valid _ _ _ _ h)

theorem notSelf (i : ℕ) (g : D.live i i) : False := (lt_irrefl _) g.2.2

end ES7.Board
