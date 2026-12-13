module

public import HerzogSchonheim.Comparison2520
import HerzogSchonheim.Prices2520x0
import HerzogSchonheim.Prices2520x48
import HerzogSchonheim.Prices2520x96
import HerzogSchonheim.Prices2520x144
import HerzogSchonheim.Prices2520x192
import HerzogSchonheim.Prices2520x240
import HerzogSchonheim.Prices2520x288
import HerzogSchonheim.Prices2520x336
import HerzogSchonheim.Prices2520x384
import HerzogSchonheim.Prices2520x432
import HerzogSchonheim.Prices2520x480

/-! # Verification of the complete list of numerical certificates -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
universe v

theorem run.sound {ls : List (List ℕ)} {zs : List (ℕ × ℕ)} (h : run ls zs) :
    ∀ l ∈ ls, ∃ z, replay l z := by
  induction ls generalizing zs with
  | nil => simp
  | cons a t ih =>
    cases zs with
    | nil => contradiction
    | cons b u =>
      rw [run] at h
      rw [List.forall_mem_cons]
      exact ⟨⟨b,h.1⟩,ih h.2⟩

private theorem next {ls : List (List ℕ)} {zs : List (ℕ × ℕ)} {i : ℕ}
    (h : run ((ls.drop i).take 48) zs) (l : List ℕ) (hl : l ∈ ls.drop i) :
    (∃ z, replay l z) ∨ l ∈ ls.drop (i+48) := by
  have hh : l ∈ (ls.drop i).take 48 ++ (ls.drop i).drop 48 := by
    rwa [List.take_append_drop]
  rw [List.mem_append,List.drop_drop] at hh
  exact hh.imp (h.sound l) id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked (l : List ℕ) (hl : l ∈ chains orders) : ∃ z, replay l z := by
  rcases next check_0 l hl with h | hl
  · exact h
  rcases next check_48 l hl with h | hl
  · exact h
  rcases next check_96 l hl with h | hl
  · exact h
  rcases next check_144 l hl with h | hl
  · exact h
  rcases next check_192 l hl with h | hl
  · exact h
  rcases next check_240 l hl with h | hl
  · exact h
  rcases next check_288 l hl with h | hl
  · exact h
  rcases next check_336 l hl with h | hl
  · exact h
  rcases next check_384 l hl with h | hl
  · exact h
  rcases next check_432 l hl with h | hl
  · exact h
  rcases next check_480 l hl with h | hl
  · exact h
  have hc : (chains orders).length = 516 := by decide +kernel
  rw [List.drop_eq_nil_of_le (by omega)] at hl
  contradiction

def ManualBounds : Prop := ∀ z ∈ manual, ∀ F : ℕ → Piece Alt7,
  (∀ a ∈ z.1, (F a).size = a) → z.2 ≤ (pile F z.1).ncard

theorem of_bounds {n : ℕ} (hn : 0 < n) (hp : 5040 ∣ n) (hm : ManualBounds) :
    Comparison.{0,v} (psi n) fee := comparison hn hp (sufficient checked hm)

end HerzogSchonheim.Exponents.Alt7

