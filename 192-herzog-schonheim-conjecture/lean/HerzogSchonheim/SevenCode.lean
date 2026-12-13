module

public import HerzogSchonheim.PrimeSeven
import Mathlib.Tactic.FinCases

/-! # Multiplication on the seven images, stored as base-eight digits -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Equiv

def pack (a b c d e f g : ℕ) : ℕ :=
  a + 8*(b + 8*(c + 8*(d + 8*(e + 8*(f + 8*g)))))

def word (x : Alt7) := pack (x.val 0).val (x.val 1).val (x.val 2).val (x.val 3).val
  (x.val 4).val (x.val 5).val (x.val 6).val

def digit (x i : ℕ) := x / 8^i % 8

def compose (x y : ℕ) : ℕ := pack
  (digit x (digit y 0)) (digit x (digit y 1)) (digit x (digit y 2))
  (digit x (digit y 3)) (digit x (digit y 4)) (digit x (digit y 5)) (digit x (digit y 6))

set_option maxHeartbeats 800000 in
theorem read_word (x : Alt7) (i : Fin 7) : digit (word x) i.val = (x.val i).val := by
  have h0 := (x.val 0).isLt
  have h1 := (x.val 1).isLt
  have h2 := (x.val 2).isLt
  have h3 := (x.val 3).isLt
  have h4 := (x.val 4).isLt
  have h5 := (x.val 5).isLt
  have h6 := (x.val 6).isLt
  fin_cases i <;> norm_num [digit, word, pack, Fin.isValue] <;> omega

theorem word_injective : Function.Injective word := by
  intro x y he
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact Fin.ext (by rw [← read_word, ← read_word, he])

theorem word_mul (x y : Alt7) : word (x*y) = compose (word x) (word y) := by
  have h (i : Fin 7) : digit (word x) (digit (word y) i.val) = ((x*y).val i).val := by
    rw [read_word, read_word]; rfl
  unfold compose
  change _ = pack (digit (word x) (digit (word y) (0:Fin 7).val)) (digit (word x) (digit (word y) (1:Fin 7).val)) (digit (word x) (digit (word y) (2:Fin 7).val)) (digit (word x) (digit (word y) (3:Fin 7).val)) (digit (word x) (digit (word y) (4:Fin 7).val)) (digit (word x) (digit (word y) (5:Fin 7).val)) (digit (word x) (digit (word y) (6:Fin 7).val))
  simp only [h]
  rfl

end HerzogSchonheim.Exponents.Alt7
