import ES7.Labels

noncomputable section
namespace ES7.Board
open Finset Frame
variable (D : Board)

def used (i : ℕ) := i ∈ D.names
instance (i : ℕ) : Decidable (D.used i) := inferInstanceAs (Decidable (i ∈ D.names))
def prefixSize (i : ℕ) := (D.names.filter (· < i)).card
def count (i k : ℕ) := k ≤ D.prefixSize i

theorem init0 : D.used 0 := D.initial.1
theorem init1 : D.used 1 := D.initial.2.1
theorem init2 (h : ¬ D.used 2) (g : ¬ D.used 3) : False := D.initial.2.2.elim h g

theorem addRow (i : ℕ) : D.prefixSize (i+1) = D.prefixSize i + if D.used i then 1 else 0 := by
  classical
  by_cases h : D.used i
  · have eq : D.names.filter (· < i+1) = insert i (D.names.filter (· < i)) := by
      ext j
      simp only [mem_insert,mem_filter]
      have h' : i ∈ D.names := h
      constructor
      · rintro ⟨hj,lt⟩
        exact (Nat.lt_succ_iff.mp lt).eq_or_lt.imp id (fun e => ⟨hj,e⟩)
      rintro (rfl | ⟨hj,lt⟩)
      · exact ⟨h',by omega⟩
      exact ⟨hj,by omega⟩
    rw [ite_eq_left h,prefixSize,eq,card_insert_of_notMem (by simp)]
    rfl
  have eq : D.names.filter (· < i+1) = D.names.filter (· < i) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj,lt⟩
      exact ⟨hj,(Nat.lt_succ_iff.mp lt).lt_of_ne (fun he => h (he ▸ hj))⟩
    exact fun hh => ⟨hh.1,hh.2.trans (Nat.lt_succ_self _)⟩
  rw [ite_eq_right h,add_zero,prefixSize,eq]
  rfl

theorem count0 (i : ℕ) : D.count i 0 := Nat.zero_le _

theorem countHigh (i k : ℕ) (g : decide (i < k) = true) (h : D.count i k) : False := by
  have sub : D.names.filter (· < i) ⊆ Finset.range i := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  have le := card_le_card sub
  rw [card_range] at le
  exact (of_decide_eq_true g).not_ge (le_trans h le)

theorem growCount (i k : ℕ) (h : D.count i k) : D.count (i+1) k := by
  classical
  unfold count at *
  rw [addRow]
  exact h.trans (Nat.le_add_right _ _)

theorem incCount (i k : ℕ) (h : D.count i k) (p : D.used i) : D.count (i+1) (k+1) := by
  classical
  unfold count at *
  rw [addRow,ite_eq_left p]
  omega

theorem prevCount (i k : ℕ) (h : D.count (i+1) (k+1)) : D.count i k := by
  classical
  unfold count at *
  rw [addRow] at h
  split at h <;> omega

theorem sameCount (i k : ℕ) (h : D.count (i+1) k) (n : ¬ D.used i) : D.count i k := by
  classical
  unfold count at *
  rwa [addRow,ite_eq_right n,add_zero] at h

theorem finalCount : D.prefixSize 35 = 24 := by
  unfold prefixSize
  rw [filter_true_of_mem (fun _ hi => D.below hi),D.names_card]

theorem total : D.count 35 24 := D.finalCount.ge
theorem excess (h : D.count 35 25) : False := by
  rw [count,finalCount] at h
  omega

theorem isActive (i : ℕ) (h : D.used i) : D.active i := .inl h
theorem isTail (i : ℕ) (h : decide (35 ≤ i ∧ i < 39) = true) : D.active i := .inr (of_decide_eq_true h)
theorem leftUsed (i j : ℕ) (h : decide (i < 35) = true) (g : D.live i j) : D.used i :=
  D.low g.1 (of_decide_eq_true h)
theorem rightUsed (i j : ℕ) (h : decide (j < 35) = true) (g : D.live i j) : D.used j :=
  D.low g.2.1 (of_decide_eq_true h)
theorem before (i j : ℕ) (g : D.live i j) : D.earlier i j := g.2.2
theorem after (i j : ℕ) (g : D.live i j) (h : D.earlier j i) : False :=
  (lt_asymm g.2.2 h)
theorem liveF (i j : ℕ) (g : decide (i < j ∧ (35 ≤ j ∨
    (column i 0 ≤ column j 0 ∧ column i 1 ≤ column j 1 ∧ column i 2 ≤ column j 2 ∧
     column i 3 ≤ column j 3))) = true) (a : D.active i) (b : D.active j) :
    D.live i j := ⟨a,b,D.forced i j g a b⟩
theorem liveA (i j : ℕ) (a : D.active i) (b : D.active j) (ord : D.earlier i j) :
    D.live i j := ⟨a,b,ord⟩
theorem liveB (i j : ℕ) (g : decide (i ≠ j) = true)
    (a : D.active i) (b : D.active j) (ord : ¬ D.earlier j i) :
    D.live i j := ⟨a,b,D.reverse_lt b a (of_decide_eq_true g).symm ord⟩
theorem impossible (i j : ℕ) (g : decide (j < i ∧ (35 ≤ i ∨
    (column j 0 ≤ column i 0 ∧ column j 1 ≤ column i 1 ∧ column j 2 ≤ column i 2 ∧
     column j 3 ≤ column i 3))) = true) (h : D.live i j) : False :=
  D.after i j h (D.forced j i g h.2.1 h.1)
-- Finite elimination

theorem allLast 
    (h0 : ¬ D.lastAt 0)
    (h1 : ¬ D.lastAt 1)
    (h2 : ¬ D.lastAt 2)
    (h3 : ¬ D.lastAt 3)
    (h4 : ¬ D.lastAt 4)
    (h5 : ¬ D.lastAt 5)
    (h6 : ¬ D.lastAt 6)
    (h7 : ¬ D.lastAt 7)
    (h8 : ¬ D.lastAt 8)
    (h9 : ¬ D.lastAt 9)
    (h10 : ¬ D.lastAt 10)
    (h11 : ¬ D.lastAt 11)
    (h12 : ¬ D.lastAt 12)
    (h13 : ¬ D.lastAt 13)
    (h14 : ¬ D.lastAt 14)
    (h15 : ¬ D.lastAt 15)
    (h16 : ¬ D.lastAt 16)
    (h17 : ¬ D.lastAt 17)
    (h18 : ¬ D.lastAt 18)
    (h19 : ¬ D.lastAt 19)
    (h20 : ¬ D.lastAt 20)
    (h21 : ¬ D.lastAt 21)
    (h22 : ¬ D.lastAt 22)
    (h23 : ¬ D.lastAt 23)
    (h24 : ¬ D.lastAt 24)
    (h25 : ¬ D.lastAt 25)
    (h26 : ¬ D.lastAt 26)
    (h27 : ¬ D.lastAt 27)
    (h28 : ¬ D.lastAt 28)
    (h29 : ¬ D.lastAt 29)
    (h30 : ¬ D.lastAt 30)
    (h31 : ¬ D.lastAt 31)
    (h32 : ¬ D.lastAt 32)
    (h33 : ¬ D.lastAt 33)
    (h34 : ¬ D.lastAt 34) : False := by
  obtain ⟨i,hi,hu⟩ := D.existsLast
  have rangeI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases rangeI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 hu
  · exact h1 hu
  · exact h2 hu
  · exact h3 hu
  · exact h4 hu
  · exact h5 hu
  · exact h6 hu
  · exact h7 hu
  · exact h8 hu
  · exact h9 hu
  · exact h10 hu
  · exact h11 hu
  · exact h12 hu
  · exact h13 hu
  · exact h14 hu
  · exact h15 hu
  · exact h16 hu
  · exact h17 hu
  · exact h18 hu
  · exact h19 hu
  · exact h20 hu
  · exact h21 hu
  · exact h22 hu
  · exact h23 hu
  · exact h24 hu
  · exact h25 hu
  · exact h26 hu
  · exact h27 hu
  · exact h28 hu
  · exact h29 hu
  · exact h30 hu
  · exact h31 hu
  · exact h32 hu
  · exact h33 hu
  · exact h34 hu

theorem allPred (c : Bool) (j k r : ℕ) (g : decide (j < 35) = true) (u : D.I c j k (r+1))
    (h0 : ¬ D.pred c 0 j k r)
    (h1 : ¬ D.pred c 1 j k r)
    (h2 : ¬ D.pred c 2 j k r)
    (h3 : ¬ D.pred c 3 j k r)
    (h4 : ¬ D.pred c 4 j k r)
    (h5 : ¬ D.pred c 5 j k r)
    (h6 : ¬ D.pred c 6 j k r)
    (h7 : ¬ D.pred c 7 j k r)
    (h8 : ¬ D.pred c 8 j k r)
    (h9 : ¬ D.pred c 9 j k r)
    (h10 : ¬ D.pred c 10 j k r)
    (h11 : ¬ D.pred c 11 j k r)
    (h12 : ¬ D.pred c 12 j k r)
    (h13 : ¬ D.pred c 13 j k r)
    (h14 : ¬ D.pred c 14 j k r)
    (h15 : ¬ D.pred c 15 j k r)
    (h16 : ¬ D.pred c 16 j k r)
    (h17 : ¬ D.pred c 17 j k r)
    (h18 : ¬ D.pred c 18 j k r)
    (h19 : ¬ D.pred c 19 j k r)
    (h20 : ¬ D.pred c 20 j k r)
    (h21 : ¬ D.pred c 21 j k r)
    (h22 : ¬ D.pred c 22 j k r)
    (h23 : ¬ D.pred c 23 j k r)
    (h24 : ¬ D.pred c 24 j k r)
    (h25 : ¬ D.pred c 25 j k r)
    (h26 : ¬ D.pred c 26 j k r)
    (h27 : ¬ D.pred c 27 j k r)
    (h28 : ¬ D.pred c 28 j k r)
    (h29 : ¬ D.pred c 29 j k r)
    (h30 : ¬ D.pred c 30 j k r)
    (h31 : ¬ D.pred c 31 j k r)
    (h32 : ¬ D.pred c 32 j k r)
    (h33 : ¬ D.pred c 33 j k r)
    (h34 : ¬ D.pred c 34 j k r) : False := by
  obtain ⟨i,hi,hu⟩ := D.hasPred c j k r g u
  have rangeI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases rangeI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 hu
  · exact h1 hu
  · exact h2 hu
  · exact h3 hu
  · exact h4 hu
  · exact h5 hu
  · exact h6 hu
  · exact h7 hu
  · exact h8 hu
  · exact h9 hu
  · exact h10 hu
  · exact h11 hu
  · exact h12 hu
  · exact h13 hu
  · exact h14 hu
  · exact h15 hu
  · exact h16 hu
  · exact h17 hu
  · exact h18 hu
  · exact h19 hu
  · exact h20 hu
  · exact h21 hu
  · exact h22 hu
  · exact h23 hu
  · exact h24 hu
  · exact h25 hu
  · exact h26 hu
  · exact h27 hu
  · exact h28 hu
  · exact h29 hu
  · exact h30 hu
  · exact h31 hu
  · exact h32 hu
  · exact h33 hu
  · exact h34 hu

theorem allCorner (j x y : ℕ) (g : decide (j < 35 ∧ x < 4 ∧ column j x = y+1 ∧ (x+1 < 4 → column j (x+1) ≤ y)) = true) (h : D.used j)
    (h0 : ¬ D.label 0 j x y)
    (h1 : ¬ D.label 1 j x y)
    (h2 : ¬ D.label 2 j x y)
    (h3 : ¬ D.label 3 j x y)
    (h4 : ¬ D.label 4 j x y)
    (h5 : ¬ D.label 5 j x y)
    (h6 : ¬ D.label 6 j x y)
    (h7 : ¬ D.label 7 j x y)
    (h8 : ¬ D.label 8 j x y)
    (h9 : ¬ D.label 9 j x y)
    (h10 : ¬ D.label 10 j x y)
    (h11 : ¬ D.label 11 j x y)
    (h12 : ¬ D.label 12 j x y)
    (h13 : ¬ D.label 13 j x y)
    (h14 : ¬ D.label 14 j x y)
    (h15 : ¬ D.label 15 j x y)
    (h16 : ¬ D.label 16 j x y)
    (h17 : ¬ D.label 17 j x y)
    (h18 : ¬ D.label 18 j x y)
    (h19 : ¬ D.label 19 j x y)
    (h20 : ¬ D.label 20 j x y)
    (h21 : ¬ D.label 21 j x y)
    (h22 : ¬ D.label 22 j x y)
    (h23 : ¬ D.label 23 j x y)
    (h24 : ¬ D.label 24 j x y)
    (h25 : ¬ D.label 25 j x y)
    (h26 : ¬ D.label 26 j x y)
    (h27 : ¬ D.label 27 j x y)
    (h28 : ¬ D.label 28 j x y)
    (h29 : ¬ D.label 29 j x y)
    (h30 : ¬ D.label 30 j x y)
    (h31 : ¬ D.label 31 j x y)
    (h32 : ¬ D.label 32 j x y)
    (h33 : ¬ D.label 33 j x y)
    (h34 : ¬ D.label 34 j x y) : False := by
  obtain ⟨i,hi,hu⟩ := D.corner j x y g h
  have rangeI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases rangeI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 hu
  · exact h1 hu
  · exact h2 hu
  · exact h3 hu
  · exact h4 hu
  · exact h5 hu
  · exact h6 hu
  · exact h7 hu
  · exact h8 hu
  · exact h9 hu
  · exact h10 hu
  · exact h11 hu
  · exact h12 hu
  · exact h13 hu
  · exact h14 hu
  · exact h15 hu
  · exact h16 hu
  · exact h17 hu
  · exact h18 hu
  · exact h19 hu
  · exact h20 hu
  · exact h21 hu
  · exact h22 hu
  · exact h23 hu
  · exact h24 hu
  · exact h25 hu
  · exact h26 hu
  · exact h27 hu
  · exact h28 hu
  · exact h29 hu
  · exact h30 hu
  · exact h31 hu
  · exact h32 hu
  · exact h33 hu
  · exact h34 hu

theorem allLabel (i j : ℕ) (g : D.live i j)
    (h00 : ¬ D.label i j 0 0)
    (h01 : ¬ D.label i j 0 1)
    (h02 : ¬ D.label i j 0 2)
    (h03 : ¬ D.label i j 0 3)
    (h10 : ¬ D.label i j 1 0)
    (h11 : ¬ D.label i j 1 1)
    (h12 : ¬ D.label i j 1 2)
    (h13 : ¬ D.label i j 1 3)
    (h20 : ¬ D.label i j 2 0)
    (h21 : ¬ D.label i j 2 1)
    (h22 : ¬ D.label i j 2 2)
    (h23 : ¬ D.label i j 2 3)
    (h30 : ¬ D.label i j 3 0)
    (h31 : ¬ D.label i j 3 1)
    (h32 : ¬ D.label i j 3 2)
    (h33 : ¬ D.label i j 3 3) : False := by
  obtain ⟨x,hx,y,hy,u⟩ := D.hasLabel i j g
  have xx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have yy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases xx with rfl | rfl | rfl | rfl <;> rcases yy with rfl | rfl | rfl | rfl
  · exact h00 u
  · exact h01 u
  · exact h02 u
  · exact h03 u
  · exact h10 u
  · exact h11 u
  · exact h12 u
  · exact h13 u
  · exact h20 u
  · exact h21 u
  · exact h22 u
  · exact h23 u
  · exact h30 u
  · exact h31 u
  · exact h32 u
  · exact h33 u

end ES7.Board
