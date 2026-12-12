import ES7.Special

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n : ℕ} (D : Contact β n)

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

theorem finalCount : D.prefixSize 20 = ordinary β - n := by
  unfold prefixSize
  rw [filter_true_of_mem (fun _ hi => D.below hi),D.names_card]

theorem total : D.count 20 (ordinary β - n) := D.finalCount.ge
theorem excess (h : D.count 20 (ordinary β - n + 1)) : False := by
  rw [count,finalCount] at h
  omega

theorem isActive (i : ℕ) (h : D.used i) : D.active i := .inl h
theorem isTail (i : ℕ) (h : decide (20 ≤ i ∧ i ≤ n+24+lastIdx β) = true) : D.active i := .inr (of_decide_eq_true h)
theorem leftUsed (i j : ℕ) (h : decide (i < 20) = true) (g : D.live i j) : D.used i :=
  D.lowActive g.1 (of_decide_eq_true h)
theorem rightUsed (i j : ℕ) (h : decide (j < 20) = true) (g : D.live i j) : D.used j :=
  D.lowActive g.2.1 (of_decide_eq_true h)
theorem before (i j : ℕ) (g : D.live i j) : D.earlier i j := g.2.2
theorem after (i j : ℕ) (g : D.live i j) (h : D.earlier j i) : False :=
  (lt_asymm g.2.2 h)
theorem liveF (i j : ℕ) (g : decide (i < j ∧ (n+20 ≤ j ∨
    (j < 20 ∧ lowColumn i 0 ≤ lowColumn j 0 ∧ lowColumn i 1 ≤ lowColumn j 1 ∧ lowColumn i 2 ≤ lowColumn j 2) ∨
    (20 ≤ j ∧ (20 ≤ i ∨ lowColumn i 0 ≤ 1)))) = true)
    (a : D.active i) (b : D.active j) : D.live i j := ⟨a,b,D.forced i j g a b⟩
theorem impossible (i j : ℕ) (g : decide (j < i ∧ (n+20 ≤ i ∨
    (i < 20 ∧ lowColumn j 0 ≤ lowColumn i 0 ∧ lowColumn j 1 ≤ lowColumn i 1 ∧ lowColumn j 2 ≤ lowColumn i 2) ∨
    (20 ≤ i ∧ (20 ≤ j ∨ lowColumn j 0 ≤ 1)))) = true)
    (h : D.live i j) : False := D.after i j h (D.forced j i g h.2.1 h.1)
theorem liveA (i j : ℕ) (a : D.active i) (b : D.active j) (ord : D.earlier i j) :
    D.live i j := ⟨a,b,ord⟩
theorem liveB (i j : ℕ) (g : decide (i ≠ j) = true)
    (a : D.active i) (b : D.active j) (ord : ¬ D.earlier j i) :
    D.live i j := ⟨a,b,D.reverse_lt b a (of_decide_eq_true g).symm ord⟩

theorem fullUsed (i : ℕ) (g : decide (ordinary β - n = 20 ∧ i < 20) = true) : D.used i := by
  obtain ⟨cnt,hi⟩ := of_decide_eq_true g
  have eq : D.names = Finset.range 20 := by
    apply eq_of_subset_of_card_le (fun _ h => mem_range.mpr (D.below h))
    rw [card_range,D.names_card,cnt]
  exact (show i ∈ D.names by rw [eq]; exact mem_range.mpr hi)

theorem highToTail (i j : ℕ)
    (g : decide (20 ≤ i ∧ i < n+20 ∧ n+20 ≤ j ∧ j ≤ n+24+lastIdx β) = true) : D.live i j := by
  obtain ⟨lo,hi,lt,hj⟩ := of_decide_eq_true g
  have a : D.active i := .inr ⟨lo,by omega⟩
  have b : D.active j := .inr ⟨by omega,hj⟩
  exact ⟨a,b,D.early_late a b (by omega) lt⟩

theorem notSelf (i : ℕ) (g : D.live i i) : False := lt_irrefl _ g.2.2

-- Each long disjunction eliminates a finite existential witness.
def Below (_D : Contact β n) (s : ℕ) (P : ℕ → Prop) : Prop := ∃ i < s, P i
theorem peel (s : ℕ) (P : ℕ → Prop) (h : D.Below (s+1) P) (u : ¬ P s) :
    D.Below s P := by
  obtain ⟨i,hi,pi⟩ := h
  exact ⟨i,(Nat.lt_succ_iff.mp hi).lt_of_ne (by rintro rfl; exact u pi),pi⟩
theorem done (P : ℕ → Prop) (h : D.Below 0 P) : False := by
  obtain ⟨i,hi,_⟩ := h
  omega

def atRank (j r i : ℕ) := D.I true i j r
def box (j x y i : ℕ) := D.label i j x y

theorem nMove (c : Bool) (i j r s : ℕ)
    (g : decide (∀ x : Fin 5, ∀ y : Fin 4, allowed β n i j x y →
       r ≤ (if c then x.val else y.val) → s ≤ (if c then x.val else y.val)) = true)
    (u : ¬ D.I c i j s) : ¬ D.I c i j r := fun t => u (D.moveI c i j r s g t)
theorem nLiveI (c : Bool) (i j r : ℕ) (g : ¬ D.live i j) : ¬ D.I c i j r :=
  fun u => g u.1
theorem nLiveO (i j r : ℕ) (g : ¬ D.live i j) : ¬ D.O i j r :=
  fun u => g (D.liveO i j r u)
theorem noPivot (c : Bool) (j r i : ℕ) (g : ¬ D.I c i j r) : ¬ D.pivot c j r i :=
  fun u => g u.1
theorem noDown (j r k : ℕ) (g : ¬ D.O j k r) : ¬ D.down j r k :=
  fun u => g u.1
theorem noBox (i j x y : ℕ) (g : ¬ D.live i j) : ¬ D.label i j x y :=
  fun u => g u.1.1

theorem pivotCont (c : Bool) (j r k : ℕ) (u : D.I c j k (r+1)) :
    ∃ i < n+25+lastIdx β, D.pivot c j r i := by
  obtain ⟨i,h,_⟩ := D.attainable _ _ _ _ u
  exact D.choosePivot c j r ⟨i,h⟩

private theorem shorten (i j r s : ℕ) (h : r ≤ s) (u : D.I true i j s) : D.I true i j r := by
  obtain ⟨x,_,y,_,l⟩ := D.hasLabel i j u.1
  exact (D.rank_iff true i j x y r l).mpr (h.trans ((D.rank_iff true i j x y s l).mp u))

theorem pivotInit (c : Bool) (j r : ℕ) (guard : decide
    ((j < 20 ∧ (if c then r < 3 ∧ 0 < lowColumn j r else r < lowColumn j 0)) ∨
     (c = true ∧ 20 ≤ j ∧ j < n+20 ∧ r ≤ 3) ∨ (c = true ∧ special β n j ∧ r ≤ 4)) = true)
    (hj : D.active j) : ∃ i < n+25+lastIdx β, D.pivot c j r i := by
  apply D.choosePivot
  rcases of_decide_eq_true guard with ⟨lj,h⟩ | ⟨rfl,lo,hi,b⟩ | ⟨rfl,sp,b⟩
  · have jl := D.low_mem hj lj
    have jw := D.lowW jl
    have col := (D.fits jl).2
    rw [D.low_idx hj lj] at col
    cases c
    · obtain ⟨x,hx,xj,_,q⟩ := ((D.col_spec jw 0).2 r).mpr (by rw [col _ (by decide)]; exact h)
      obtain ⟨i,_,ai,eq⟩ := D.W_onto hx
      exact ⟨i,⟨ai,hj,eq.trans_lt xj⟩,by rw [eq]; exact q⟩
    change r < 3 ∧ 0 < lowColumn j r at h
    obtain ⟨x,hx,xj,p,_⟩ := ((D.col_spec jw r).2 0).mpr (by rw [col _ h.1]; exact h.2)
    obtain ⟨i,_,ai,eq⟩ := D.W_onto hx
    exact ⟨i,⟨ai,hj,eq.trans_lt xj⟩,by rw [eq]; exact p⟩
  · obtain ⟨i,_,u⟩ := D.highRank j (decide_eq_true ⟨lo,hi⟩)
    exact ⟨i,D.shorten i j r _ b u⟩
  obtain ⟨i,_,u⟩ := D.specRank j (decide_eq_true sp)
  exact ⟨i,D.shorten i j r _ b u⟩

end ES7.Contact
