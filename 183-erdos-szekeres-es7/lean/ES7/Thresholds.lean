import ES7.Domain

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n : ℕ} (D : Contact β n)

set_option synthInstance.maxSize 4096 in
instance (i j x y : ℕ) : Decidable (allowed β n i j x y) := by
  unfold allowed special left right
  infer_instance

theorem moveI (c : Bool) (i j r s : ℕ)
    (g : decide (∀ x : Fin 5, ∀ y : Fin 4, allowed β n i j x y →
       r ≤ (if c then x.val else y.val) → s ≤ (if c then x.val else y.val)) = true)
    (u : D.I c i j r) : D.I c i j s := by
  obtain ⟨x,hx,y,hy,h⟩ := D.hasLabel i j u.1
  exact (D.rank_iff c i j x y s h).mpr
    (of_decide_eq_true g ⟨x,hx⟩ ⟨y,hy⟩ (D.valid _ _ _ _ h) ((D.rank_iff c i j x y r h).mp u))

theorem absent (i j : ℕ) (g : decide (∀ x : Fin 5, ∀ y : Fin 4, ¬ allowed β n i j x y) = true)
    (l : D.live i j) : False := by
  obtain ⟨x,hx,y,hy,h⟩ := D.hasLabel i j l
  exact of_decide_eq_true g ⟨x,hx⟩ ⟨y,hy⟩ (D.valid _ _ _ _ h)

theorem minCap (i j x r : ℕ)
    (g : decide (∀ y : Fin 4, allowed β n i j x y → r ≤ y.val) = true)
    (u : D.I true i j x) (v : ¬ D.I true i j (x+1)) : D.I false i j r := by
  obtain ⟨a,_,y,hy,h⟩ := D.hasLabel i j u.1
  have le : x ≤ a := (D.rank_iff true i j a y x h).mp u
  have lt : ¬ x+1 ≤ a := mt (D.rank_iff true i j a y (x+1) h).mpr v
  obtain rfl : x = a := by omega
  exact (D.rank_iff false i j x y r h).mpr (of_decide_eq_true g ⟨y,hy⟩ (D.valid _ _ _ _ h))

theorem maxCap (i j x r : ℕ)
    (g : decide (∀ y : Fin 4, allowed β n i j x y → y.val < r) = true)
    (u : D.I true i j x) (v : ¬ D.I true i j (x+1)) (t : D.I false i j r) : False := by
  obtain ⟨a,_,y,hy,h⟩ := D.hasLabel i j u.1
  have le : x ≤ a := (D.rank_iff true i j a y x h).mp u
  have lt : ¬ x+1 ≤ a := mt (D.rank_iff true i j a y (x+1) h).mpr v
  obtain rfl : x = a := by omega
  exact (of_decide_eq_true g ⟨y,hy⟩ (D.valid _ _ _ _ h)).not_ge ((D.rank_iff false i j x y r h).mp t)

def flag (c : Bool) (i j r : ℕ) : Prop := if r = 0 then D.live i j else D.I c i j r
def pair (i j r s : ℕ) := D.flag true i j r ∧ D.flag false i j s

theorem onFlag (c : Bool) (i j r : ℕ) (h : D.I c i j r) : D.flag c i j r := by
  unfold flag
  split
  · exact h.1
  exact h

theorem both (i j r s : ℕ) (u : D.flag true i j r) (v : D.flag false i j s) : D.pair i j r s := ⟨u,v⟩
theorem partL (i j r s : ℕ) (u : D.pair i j r s) : D.flag true i j r := u.1
theorem partR (i j r s : ℕ) (u : D.pair i j r s) : D.flag false i j s := u.2

theorem corner (j x y : ℕ) (g : decide (j < 20 ∧ x < 3 ∧ lowColumn j x = y+1 ∧
    (x+1 < 3 → lowColumn j (x+1) ≤ y)) = true) (hj : j ∈ D.names) :
    ∃ i < n+20, D.label i j x y := by
  obtain ⟨lj,hx,e,bound⟩ := of_decide_eq_true g
  have jl := D.low_mem (.inl hj) lj
  have jw := D.lowW jl
  have col := (D.fits jl).2
  rw [D.low_idx (.inl hj) lj] at col
  obtain ⟨u,uw,uj,p,q⟩ := ((D.col_spec jw x).2 y).mpr (by rw [col _ hx,e]; omega)
  obtain ⟨i,hi,ai,eq⟩ := D.W_onto uw
  have l : D.live i j := ⟨ai,.inl hj,eq.trans_lt uj⟩
  refine ⟨i,hi,⟨l,by rw [eq]; exact p⟩,⟨l,by rw [eq]; exact q⟩,?_,?_⟩
  · rintro ⟨_,v⟩
    rw [eq] at v
    have h : D.hit (D.p j) (x+1) y := ⟨u,uw,uj,v,q⟩
    have xr := (D.cell_bounds jl h).1
    have lt := ((D.col_spec jw (x+1)).2 _).mp h
    rw [col _ xr] at lt
    exact lt.not_ge (bound xr)
  rintro ⟨_,v⟩
  rw [eq] at v
  have lt := ((D.col_spec jw x).2 (y+1)).mp ⟨u,uw,uj,p,v⟩
  rw [col _ hx,e] at lt
  exact lt.false

theorem impossibleLabel (i j x y : ℕ) (g : decide (¬ allowed β n i j x y) = true)
    (h : D.label i j x y) : False :=
  of_decide_eq_true g (D.valid i j x y h)

theorem forbidPair (i j x y r s : ℕ) (g : decide (r ≤ x ∧ s ≤ y) = true)
    (u : ¬ D.pair i j r s) (h : D.label i j x y) : False := by
  obtain ⟨a,b⟩ := of_decide_eq_true g
  exact u ⟨D.onFlag _ _ _ _ ((D.rank_iff true i j x y r h).mpr a),
    D.onFlag _ _ _ _ ((D.rank_iff false i j x y s h).mpr b)⟩

end ES7.Contact
