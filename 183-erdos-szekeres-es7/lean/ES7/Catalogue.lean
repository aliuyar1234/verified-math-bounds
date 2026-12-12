import ES7.Shapes

noncomputable section
namespace ES7
open Finset Frame

/-- The nonincreasing tuples from the 4 by 3 rectangle in area order.
Each tuple occupies a byte with the first column in the low two bits. -/
def column (i r : ℕ) : ℕ := (0xffbf7faf3f6fab2f5f6baa1f2b5b6a0f1b572a5a0b171a56070a165503061502050100 >>> (8*i + 2*r)) &&& 3

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem catalogue_complete :
    ∀ a b c d : Fin 4, d ≤ c → c ≤ b → b ≤ a → ∃ i : Fin 35,
      column i 0 = a ∧ column i 1 = b ∧ column i 2 = c ∧ column i 3 = d := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem catalogue_unique :
    ∀ i j : Fin 35, column i 0 = column j 0 → column i 1 = column j 1 →
      column i 2 = column j 2 → column i 3 = column j 3 → i = j := by
  decide +kernel

namespace Window
variable (D : Window)

def Fits (y : ℝ) (i : ℕ) : Prop :=
  i < 35 ∧ ∀ r, r < 4 → D.col y r = column i r

theorem naming {y : ℝ} (hy : y ∈ D.W) : ∃ i, D.Fits y i := by
  let f (r : ℕ) : Fin 4 := ⟨D.col y r, Nat.lt_succ_of_le (D.col_spec hy r).1⟩
  obtain ⟨i,h0,h1,h2,h3⟩ := catalogue_complete (f 0) (f 1) (f 2) (f 3)
    (D.col_dec hy 2) (D.col_dec hy 1) (D.col_dec hy 0)
  refine ⟨i,i.isLt,?_⟩
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  exact h3.symm

def index (y : ℝ) : ℕ := if h : y ∈ D.W then (D.naming h).choose else 0

theorem fits {y : ℝ} (hy : y ∈ D.W) : D.Fits y (D.index y) := by
  rw [index,dite_eq_left hy]
  exact (D.naming hy).choose_spec

theorem index_eq {y : ℝ} {i : ℕ} (hy : y ∈ D.W) (hi : D.Fits y i) : D.index y = i := by
  have hf := D.fits hy
  have eq : ∀ r, r < 4 → column (D.index y) r = column i r :=
    fun r hr => (hf.2 r hr).symm.trans (hi.2 r hr)
  exact congrArg Fin.val (catalogue_unique ⟨_,hf.1⟩ ⟨_,hi.1⟩
    (eq 0 (by decide)) (eq 1 (by decide)) (eq 2 (by decide)) (eq 3 (by decide)))

theorem index_ne {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    D.index x ≠ D.index y := by
  obtain ⟨r,s,h,hn⟩ := D.different_label hx hy xy
  have hr := (D.cell_bounds hy h).1
  intro e
  apply hn
  rw [(D.col_spec hx r).2,(D.fits hx).2 r hr,e,← (D.fits hy).2 r hr,← (D.col_spec hy r).2]
  exact h

theorem index_inj : Set.InjOn D.index (↑D.W : Set ℝ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (D.index_ne hx hy h he).elim
  · exact h
  exact (D.index_ne hy hx h he.symm).elim

def names : Finset ℕ := D.W.image D.index

theorem names_card : D.names.card = 24 :=
  (card_image_of_injOn D.index_inj).trans D.size

theorem below {i : ℕ} (hi : i ∈ D.names) : i < 35 := by
  obtain ⟨_,hx,rfl⟩ := mem_image.mp hi
  exact (D.fits hx).1

def owner (i : ℕ) : ℝ := if h : i ∈ D.names then (mem_image.mp h).choose else D.x

theorem owns {i : ℕ} (hi : i ∈ D.names) : D.owner i ∈ D.W ∧ D.index (D.owner i) = i := by
  rw [owner,dite_eq_left hi]
  exact (mem_image.mp hi).choose_spec

theorem identify {x : ℝ} (hx : x ∈ D.W) : D.owner (D.index x) = x := by
  have h := D.owns (show D.index x ∈ D.names from mem_image_of_mem _ hx)
  exact D.index_inj h.1 hx h.2

theorem matchesCell {i : ℕ} (hi : i ∈ D.names) {r : ℕ} (hr : r < 4) (s : ℕ) :
    D.hit (D.owner i) r s ↔ s < column i r := by
  have h := D.owns hi
  rw [(D.col_spec h.1 r).2,(D.fits h.1).2 r hr,h.2]

theorem inclusion {i j : ℕ} (hi : i ∈ D.names) (hj : j ∈ D.names) (ne : i ≠ j)
    (sub : ∀ r, r < 4 → column i r ≤ column j r) : D.owner i < D.owner j := by
  rcases lt_trichotomy (D.owner i) (D.owner j) with lt | eq | gt
  · exact lt
  · exact (ne ((D.owns hi).2.symm.trans ((congrArg D.index eq).trans (D.owns hj).2))).elim
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.owns hj).1 (D.owns hi).1 gt
  have hr := (D.cell_bounds (D.owns hi).1 h).1
  exact (hn ((D.matchesCell hj hr s).mpr (((D.matchesCell hi hr s).mp h).trans_le (sub r hr)))).elim

end Window
end ES7
