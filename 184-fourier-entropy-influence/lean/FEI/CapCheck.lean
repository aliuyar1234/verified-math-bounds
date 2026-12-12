module

public import FEI.Ladder

/-! Integer upper certificates for the central binomial probabilities.
The numerator is computed using one exact division per rank. -/
@[expose] public section
noncomputable section
namespace FEI

def capNumerator (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i c => 2 * (2*i+1) * c / (i+1)) j

private theorem capNumerator_eq (j : ℕ) : capNumerator j = Nat.centralBinom j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2 * (2*j+1) * capNumerator j / (j+1) = Nat.centralBinom (j+1)
    rw [ih,← Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos j)]

def capCheck (d m : ℕ) : Bool :=
  let j := (d+1)/2
  Nat.ble (capNumerator j * 1000000000) (m * 4^j)

theorem capCheck_sound {d m : ℕ} (h : capCheck d m = true) :
    cap d ≤ (m:ℝ)/1000000000 := by
  simp only [capCheck,Nat.ble_eq,capNumerator_eq] at h
  rw [cap,central,div_le_div_iff₀ (by positivity) (by norm_num)]
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  exact hc

end FEI
