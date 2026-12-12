import ES7.Activation
import ES7.Ordered

/-! The terminal catalogue together with the four later witnesses. -/
noncomputable section
namespace ES7
open Finset Frame

structure Board extends Window where
  tail : Finset ℝ
  tailSub : tail ⊆ K
  tailCup : F.chain c tail
  q : ℕ → ℝ
  ordered : Run q tail 34 38
  start : q 34 = x

theorem Window.board (D : Window) : Nonempty Board := by
  obtain ⟨U,hu,sz,ch,xu,mn⟩ := D.cup
  obtain ⟨y,hy,my⟩ := exists_max_image U id (card_pos.mp (by omega))
  obtain ⟨q,hq,hx,_⟩ := Run.make (l := 34) (r := 38) sz (by decide)
    (show Between U D.x y from ⟨xu,hy,fun i hi => ⟨mn i hi,my i hi⟩⟩)
  exact ⟨⟨D,U,hu,ch,q,hq,hx⟩⟩

namespace Board
variable (D : Board) {i j k l : ℕ}

def active (i : ℕ) := i ∈ D.names ∨ 35 ≤ i ∧ i < 39
def p (i : ℕ) := if i < 35 then D.owner i else D.q i
def earlier (i j : ℕ) := D.p i < D.p j
def live (i j : ℕ) := D.active i ∧ D.active j ∧ D.earlier i j
def lastAt (i : ℕ) := D.index D.x = i

theorem low (hi : D.active i) (li : i < 35) : i ∈ D.names :=
  hi.resolve_right (fun h => li.not_ge h.1)

theorem low_mem (hi : D.active i) (li : i < 35) : D.p i ∈ D.W := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.low hi li)).1

theorem low_idx (hi : D.active i) (li : i < 35) : D.index (D.p i) = i := by
  rw [p,ite_eq_left li]
  exact (D.owns (D.low hi li)).2

theorem at_index {x : ℝ} (hx : x ∈ D.W) : D.p (D.index x) = x := by
  rw [p,ite_eq_left (D.fits hx).1,D.identify hx]

theorem later (hi : D.active i) (h : 35 ≤ i) : D.x < D.p i := by
  have up := (hi.resolve_left (fun hm => (D.below hm).not_ge h)).2
  rw [p,ite_eq_right (by omega),← D.start]
  exact D.ordered.lt _ _ le_rfl (by omega) (by omega)

theorem range (hi : D.active i) : i < 39 :=
  hi.elim (fun h => (D.below h).trans (by decide)) (·.2)

theorem mem (hi : D.active i) : D.p i ∈ D.core := by
  rcases lt_or_ge i 35 with lt | ge
  · exact mem_union_left _ (D.low_mem hi lt)
  have h := D.range hi
  refine mem_union_right _ (mem_filter.mpr ⟨D.tailSub ?_,D.later hi ge⟩)
  rw [p,ite_eq_right ge.not_gt]
  exact D.ordered.mem _ (by omega) (by omega)

theorem inQ (hi : D.active i) : D.p i ∈ D.F.Q :=
  D.bal.1 (D.core_sub (D.mem hi))

theorem inj (hi : D.active i) (hj : D.active j) (eq : D.p i = D.p j) : i = j := by
  rcases lt_or_ge i 35 with li | li <;> rcases lt_or_ge j 35 with lj | lj
  · exact (D.low_idx hi li).symm.trans ((congrArg D.index eq).trans (D.low_idx hj lj))
  · exact ((D.later hj lj).not_ge (eq ▸ D.mx _ (D.low_mem hi li))).elim
  · exact ((D.later hi li).not_ge (eq.symm ▸ D.mx _ (D.low_mem hj lj))).elim
  rw [p,ite_eq_right li.not_gt,p,ite_eq_right lj.not_gt] at eq
  have hi' := D.range hi
  have hj' := D.range hj
  rcases lt_trichotomy i j with lt | e | gt
  · exact ((D.ordered.lt i j (by omega) lt (by omega)).ne eq).elim
  · exact e
  exact ((D.ordered.lt j i (by omega) gt (by omega)).ne eq.symm).elim

theorem reverse_lt (hi : D.active i) (hj : D.active j) (ne : i ≠ j) (h : ¬ D.earlier i j) :
    D.earlier j i := (le_of_not_gt h).lt_of_ne (fun eq => ne (D.inj hi hj eq.symm))

theorem forced (i j : ℕ) (g : decide (i < j ∧ (35 ≤ j ∨
    (column i 0 ≤ column j 0 ∧ column i 1 ≤ column j 1 ∧ column i 2 ≤ column j 2 ∧
     column i 3 ≤ column j 3))) = true)
    (hi : D.active i) (hj : D.active j) : D.earlier i j := by
  obtain ⟨ij,h⟩ := of_decide_eq_true g
  unfold earlier
  rcases lt_or_ge j 35 with lj | lj
  · have li := ij.trans lj
    rw [p,ite_eq_left li,p,ite_eq_left lj]
    refine D.inclusion (D.low hi li) (D.low hj lj) ij.ne ?_
    obtain ⟨a,b,c,d⟩ := h.resolve_left lj.not_ge
    intro r hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl <;> assumption
  rcases lt_or_ge i 35 with li | li
  · exact (D.mx _ (D.low_mem hi li)).trans_lt (D.later hj lj)
  have j39 := D.range hj
  rw [p,ite_eq_right li.not_gt,p,ite_eq_right lj.not_gt]
  exact D.ordered.lt _ _ (by omega) ij (by omega)

theorem trans (i j k : ℕ) (a : D.live i j) (b : D.live j k) : D.live i k :=
  ⟨a.1,b.2.1,lt_trans a.2.2 b.2.2⟩

theorem prev (h : D.live i j) (lj : j < 35) : i < 35 := by
  by_contra! hi
  exact (D.later h.1 hi).not_ge (le_trans (le_of_lt h.2.2) (D.mx _ (D.low_mem h.2.1 lj)))

theorem endLive (i : ℕ) (h : D.lastAt i) : i ∈ D.names :=
  mem_image.mpr ⟨D.x,D.last,h⟩

theorem endNo (i j : ℕ) (g : decide (j < 35) = true) (h : D.lastAt i) (e : D.live i j) : False := by
  have eq := D.at_index D.last
  unfold lastAt at h
  rw [h] at eq
  exact (lt_of_eq_of_lt eq.symm e.2.2).not_ge (D.mx _ (D.low_mem e.2.1 (of_decide_eq_true g)))

theorem existsLast : ∃ i < 35, D.lastAt i := ⟨_,(D.fits D.last).1,rfl⟩

def colr (c : Bool) := if c then D.c else !D.c
@[simp] theorem colr_flip (c : Bool) : D.colr (!c) = !(D.colr c) := by
  cases c <;> simp [colr]

def raw (i j k : ℕ) : Prop :=
  let a := D.p i
  let b := D.p j
  let d := D.p k
  let lo := min a (min b d)
  let hi := max a (max b d)
  D.F.turn D.c lo (a+b+d-lo-hi) hi

def T (i j k : ℕ) : Prop :=
  if i ≤ j then
    if j ≤ k then D.raw i j k else if i ≤ k then D.raw i k j else D.raw k i j
  else
    if i ≤ k then D.raw j i k else if j ≤ k then D.raw j k i else D.raw k j i

theorem raw12 (i j k : ℕ) : D.raw i j k = D.raw j i k := by
  unfold raw
  simp only [min_left_comm (D.p i) (D.p j),max_left_comm (D.p i) (D.p j),add_comm (D.p i) (D.p j)]

theorem raw23 (i j k : ℕ) : D.raw i j k = D.raw i k j := by
  unfold raw
  simp only [min_comm (D.p j) (D.p k),max_comm (D.p j) (D.p k),add_right_comm (D.p i) (D.p j)]

theorem raw_eq (i j k : ℕ) : D.T i j k = D.raw i j k := by
  unfold T
  split
  · split
    · rfl
    split
    · exact D.raw23 _ _ _
    exact (D.raw12 _ _ _).trans (D.raw23 _ _ _)
  split
  · exact D.raw12 _ _ _
  split
  · exact (D.raw23 _ _ _).trans (D.raw12 _ _ _)
  exact (D.raw12 _ _ _).trans ((D.raw23 _ _ _).trans (D.raw12 _ _ _))

theorem orient (ij : D.earlier i j) (jk : D.earlier j k) :
    D.T i j k = D.F.turn D.c (D.p i) (D.p j) (D.p k) := by
  rw [raw_eq]
  unfold earlier at *
  simp only [raw,min_eq_left ij.le,min_eq_left jk.le,max_eq_right jk.le,max_eq_right (ij.trans jk).le]
  ring_nf

def sign (c : Bool) (i j k : ℕ) := if c then D.T i j k else ¬ D.T i j k

theorem read (c : Bool) (h : D.live i j) (g : D.live j k) (t : D.sign c i j k) :
    D.F.turn (D.colr c) (D.p i) (D.p j) (D.p k) := by
  unfold sign at t
  rw [D.orient h.2.2 g.2.2] at t
  cases c
  · exact (turn_cases D.gp D.c (D.inQ h.1) (D.inQ g.1) (D.inQ g.2.1) h.2.2 g.2.2).resolve_left t
  exact t

theorem write (c : Bool) (h : D.live i j) (g : D.live j k)
    (t : D.F.turn (D.colr c) (D.p i) (D.p j) (D.p k)) : D.sign c i j k := by
  unfold sign
  rw [D.orient h.2.2 g.2.2]
  cases c
  · exact fun u => Frame.turn.flip u t
  exact t

theorem tailT (i j k : ℕ) (g : decide (35 ≤ i ∧ i < j ∧ j < k ∧ k < 39) = true) :
    D.T i j k := by
  obtain ⟨li,ij,jk,hk⟩ := of_decide_eq_true g
  have eq : ∀ u, 35 ≤ u → D.p u = D.q u := fun u h => ite_eq_right h.not_gt
  have h1 : D.earlier i j := by
    rw [earlier,eq i li,eq j (by omega)]
    exact D.ordered.lt _ _ (by omega) ij (by omega)
  have h2 : D.earlier j k := by
    rw [earlier,eq j (by omega),eq k (by omega)]
    exact D.ordered.lt _ _ (by omega) jk (by omega)
  rw [D.orient h1 h2,eq i li,eq j (by omega),eq k (by omega)]
  exact D.tailCup _ (D.ordered.mem _ (by omega) (by omega))
    _ (D.ordered.mem _ (by omega) (by omega)) _ (D.ordered.mem _ (by omega) (by omega))
    (D.ordered.lt _ _ (by omega) ij (by omega)) (D.ordered.lt _ _ (by omega) jk (by omega))

theorem lastT (i j k : ℕ) (g : decide (35 ≤ j ∧ j < k ∧ k < 39) = true)
    (h : D.lastAt i) : D.T i j k := by
  obtain ⟨lj,jk,hk⟩ := of_decide_eq_true g
  have eq := D.at_index D.last
  unfold lastAt at h
  rw [h,← D.start] at eq
  have ej : D.p j = D.q j := ite_eq_right lj.not_gt
  have ek : D.p k = D.q k := ite_eq_right (by omega)
  have h1 : D.earlier i j := by
    rw [earlier,eq,ej]
    exact D.ordered.lt _ _ le_rfl (by omega) (by omega)
  have h2 : D.earlier j k := by
    rw [earlier,ej,ek]
    exact D.ordered.lt _ _ (by omega) jk (by omega)
  rw [D.orient h1 h2,eq,ej,ek]
  exact D.tailCup _ (D.ordered.mem _ (by omega) (by omega))
    _ (D.ordered.mem _ (by omega) (by omega)) _ (D.ordered.mem _ (by omega) (by omega))
    (D.ordered.lt _ _ le_rfl (by omega) (by omega)) (D.ordered.lt _ _ (by omega) jk (by omega))

end ES7.Board
