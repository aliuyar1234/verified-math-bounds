import Grothendieck.RadialTable

namespace Grothendieck.Radial

def shortGrid : ℕ := 2^112
def digitBits : ℕ := 116
def orderScale (u m : ℕ) : ℕ := 2^((u+1).ascFactorial m).log2.div2

def columnDigit (word j : ℕ) : ℤ :=
  ((word >>> (digitBits*j)) % 2^digitBits:ℕ)-(2^(digitBits-1):ℤ)

def checkFrom (g : ℕ) (a b : ℚ) (m : ℕ) : ℕ → ℕ → ℕ → State → Bool
  | _,0,_,_ => true
  | u,count+1,word,t =>
    decide (fits t.interval g shortGrid (orderScale u m) (columnDigit word 0)) &&
    checkFrom g a b m (u+1) count (word >>> digitBits) (updateState a b u m t)

private theorem nextDigit (word j : ℕ) :
    columnDigit (word >>> digitBits) j=columnDigit word (j+1) := by
  simp only [columnDigit,← Nat.shiftRight_add]
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm digitBits]

private theorem checkFrom_correct (g : ℕ) (a b : ℚ) (v : Bases) (m count u word : ℕ)
    (h : checkFrom g a b m u count word (state g a b v m u)=true) (j : ℕ) (hj : j<count) :
    fits (state g a b v m (u+j)).interval g shortGrid (orderScale (u+j) m) (columnDigit word j) := by
  induction count generalizing u word j with
  | zero => omega
  | succ count ih =>
    simp only [checkFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => simpa only [Nat.add_zero] using h.1
    | succ j =>
      have hh := ih (u+1) (word >>> digitBits) h.2 j (by omega)
      simpa only [nextDigit,Nat.add_right_comm u 1 j,Nat.add_assoc] using hh

def columnCheck (g a b unit n m count word : ℕ) : Bool :=
  checkFrom g ((a:ℚ)/unit) ((b:ℚ)/unit) m 0 count word
    (state g ((a:ℚ)/unit) ((b:ℚ)/unit) (bases g a b unit n) m 0)

theorem columnCheck_correct (g a b unit n m count word : ℕ) (hu : 0<unit) (hg : 0<g)
    (ha : 2*((a:ℝ)/unit)^2≤n+1) (hb : 2*((b:ℝ)/unit)^2≤n+1)
    (h : columnCheck g a b unit n m count word=true) (u : ℕ) (huc : u<count) :
    (GridBox.mk (columnDigit word u-1) (columnDigit word u+2)).Contains shortGrid
      (cell ((a:ℝ)/unit) ((b:ℝ)/unit) u m/(orderScale u m:ℝ)) := by
  have hc := checkFrom_correct g ((a:ℚ)/unit) ((b:ℚ)/unit) (bases g a b unit n) m count 0 word h u huc
  simp only [Nat.zero_add] at hc
  exact fits_contains (entry_contains g a b unit n m u hu ha hb) hg (by unfold orderScale; positivity) hc

end Grothendieck.Radial
