import ES7.Low

noncomputable section
namespace ES7
open Finset Frame

/-- The nonincreasing tuples from the 3 by 3 rectangle in area order.
Each tuple occupies a byte with the first column in the low two bits. -/
def lowColumn (i r : ℕ) : ℕ := (0x3f2f1f2b0f1b2a0b171a070a1603061502050100 >>> (8*i + 2*r)) &&& 3

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem lowCatalogue_complete :
    ∀ a b c : Fin 4, c ≤ b → b ≤ a → ∃ i : Fin 20,
      lowColumn i 0 = a ∧ lowColumn i 1 = b ∧ lowColumn i 2 = c := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem lowCatalogue_unique :
    ∀ i j : Fin 20, lowColumn i 0 = lowColumn j 0 → lowColumn i 1 = lowColumn j 1 →
      lowColumn i 2 = lowColumn j 2 → i = j := by
  decide +kernel

namespace Contact
variable {β : Bool} {n : ℕ} (D : Contact β n)

def Fits (y : ℝ) (i : ℕ) : Prop :=
  i < 20 ∧ ∀ r, r < 3 → D.col y r = lowColumn i r

theorem naming {y : ℝ} (hy : y ∈ D.low) : ∃ i, D.Fits y i := by
  let f (r : ℕ) : Fin 4 := ⟨D.col y r, Nat.lt_succ_of_le (D.col_spec (D.lowW hy) r).1⟩
  obtain ⟨i,h0,h1,h2⟩ := lowCatalogue_complete (f 0) (f 1) (f 2)
    (D.col_dec (D.lowW hy) 1) (D.col_dec (D.lowW hy) 0)
  refine ⟨i,i.isLt,?_⟩
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  exact h2.symm

def index (y : ℝ) : ℕ := if h : y ∈ D.low then (D.naming h).choose else 0

theorem fits {y : ℝ} (hy : y ∈ D.low) : D.Fits y (D.index y) := by
  rw [index,dite_eq_left hy]
  exact (D.naming hy).choose_spec

theorem index_eq {y : ℝ} {i : ℕ} (hy : y ∈ D.low) (hi : D.Fits y i) : D.index y = i := by
  have hf := D.fits hy
  have eq : ∀ r, r < 3 → lowColumn (D.index y) r = lowColumn i r :=
    fun r hr => (hf.2 r hr).symm.trans (hi.2 r hr)
  exact congrArg Fin.val (lowCatalogue_unique ⟨_,hf.1⟩ ⟨_,hi.1⟩
    (eq 0 (by decide)) (eq 1 (by decide)) (eq 2 (by decide)))

theorem index_ne {x y : ℝ} (hx : x ∈ D.low) (hy : y ∈ D.low) (xy : x < y) :
    D.index x ≠ D.index y := by
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.lowW hx) (D.lowW hy) xy
  have hr := (D.cell_bounds hy h).1
  intro e
  apply hn
  rw [(D.col_spec (D.lowW hx) r).2,(D.fits hx).2 r hr,e,← (D.fits hy).2 r hr,← (D.col_spec (D.lowW hy) r).2]
  exact h

theorem index_inj : Set.InjOn D.index (↑D.low : Set ℝ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (D.index_ne hx hy h he).elim
  · exact h
  exact (D.index_ne hy hx h he.symm).elim

def names : Finset ℕ := D.low.image D.index

theorem names_card : D.names.card = ordinary β - n :=
  (card_image_of_injOn D.index_inj).trans D.counts.2.2.1

theorem below {i : ℕ} (hi : i ∈ D.names) : i < 20 := by
  obtain ⟨_,hx,rfl⟩ := mem_image.mp hi
  exact (D.fits hx).1

def owner (i : ℕ) : ℝ := if h : i ∈ D.names then (mem_image.mp h).choose else D.q 0

theorem owns {i : ℕ} (hi : i ∈ D.names) : D.owner i ∈ D.low ∧ D.index (D.owner i) = i := by
  rw [owner,dite_eq_left hi]
  exact (mem_image.mp hi).choose_spec

theorem identify {x : ℝ} (hx : x ∈ D.low) : D.owner (D.index x) = x := by
  have h := D.owns (show D.index x ∈ D.names from mem_image_of_mem _ hx)
  exact D.index_inj h.1 hx h.2

theorem matchesCell {i : ℕ} (hi : i ∈ D.names) {r : ℕ} (hr : r < 3) (s : ℕ) :
    D.hit (D.owner i) r s ↔ s < lowColumn i r := by
  have h := D.owns hi
  rw [(D.col_spec (D.lowW h.1) r).2,(D.fits h.1).2 r hr,h.2]

theorem inclusion {i j : ℕ} (hi : i ∈ D.names) (hj : j ∈ D.names) (ne : i ≠ j)
    (sub : ∀ r, r < 3 → lowColumn i r ≤ lowColumn j r) : D.owner i < D.owner j := by
  rcases lt_trichotomy (D.owner i) (D.owner j) with lt | eq | gt
  · exact lt
  · exact (ne ((D.owns hi).2.symm.trans ((congrArg D.index eq).trans (D.owns hj).2))).elim
  obtain ⟨r,s,h,hn⟩ := D.different_label (D.lowW (D.owns hj).1) (D.lowW (D.owns hi).1) gt
  have hr := (D.cell_bounds (D.owns hi).1 h).1
  exact (hn ((D.matchesCell hj hr s).mpr (((D.matchesCell hi hr s).mp h).trans_le (sub r hr)))).elim

end Contact
end ES7
