module

public import FEI.Reveal

/-! Ordered cubes and the swap property at the last coordinate. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

inductive Ladder : Cube → Prop
  | start : Ladder unit
  | step {a : Cube} : Ladder a → Ladder (a ⊗ᶜ bit)

structure SwapSlice (u v : Fn a) : Prop where
  low : Boolean u
  high : Boolean v
  mono : ∀ s, u s ≤ v s
  swap : ∀ s t, a.sub s t → s ≠ t → v s = 1 → u t = 1

inductive SortedGate : ∀ {a : Cube}, Fn a → Prop
  | start (x : ℝ) (hx : x = 0 ∨ x = 1) : SortedGate (a := unit) (fun _ => x)
  | step {a : Cube} {u v : Fn a} : SortedGate u → SortedGate v →
      SwapSlice u v → SortedGate (appendBit u v)

theorem SortedGate.ladder {f : Fn a} (hf : SortedGate f) : Ladder a := by
  induction hf with
  | start => exact .start
  | step _ _ _ ih _ => exact .step ih

theorem SwapSlice.diffSq {u v : Fn a} (h : SwapSlice u v) (s : a.X) :
    diff u v s ^ 2 = v s - u s := by
  have hm := h.mono s
  have hl := h.low s
  have hh := h.high s
  rcases hl with l|l <;> rcases hh with k|k
  · norm_num [diff,l,k]
  · norm_num [diff,l,k]
  · norm_num [l,k] at hm
  · norm_num [diff,l,k]

def cap (d : ℕ) := central ((d+1)/2)

def SlopeOK (d : ℕ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ j ≤ d, (d.choose j : ℝ) * ((d.choose j : ℝ) - 1) ≤
    A * 2^d * ∑ k ∈ range j, (d.choose k : ℝ)

def gapTail (g : Fn a) (d : ℕ) :=
  ∑ s, if d ≤ skipCount a 0 s then power g s else 0

def gapJump (d : ℕ) := log (qGap (d-1) / qGap d)

end FEI
