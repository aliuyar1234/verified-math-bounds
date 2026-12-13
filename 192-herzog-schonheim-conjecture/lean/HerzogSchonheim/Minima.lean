module

public import HerzogSchonheim.InnerEasy
import Mathlib.Tactic.Linarith

/-! # Finite divisor certificates without changing coordinates -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Finset
open scoped Classical
variable {d : ℕ}

def reach (L miss Q : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, r =>
    if r < m ∨ r ∈ miss then Q.all (fun q => reach L miss Q m k (q*r))
    else decide (ByList L r)

theorem reach_sound {L miss Q : List ℕ} {m r k : ℕ} (hr : 0 < r)
    (ht : reach L miss Q m k r = true)
    (hQ : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ Q) (hm : m ≤ d) (ho : d ∉ miss)
    (h : r ∣ d) : ByList L d := by
  induction k generalizing r with
  | zero => simp [reach] at ht
  | succ k ih =>
    rw [reach] at ht
    split at ht
    next ht' =>
      obtain ⟨u,hu⟩ := h
      have hn : u ≠ 1 := by intro e;rw [e,mul_one] at hu;subst d;exact (ht'.resolve_right ho).not_ge hm
      obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
      have hh : q*r ∣ d := by rw [hu,mul_comm q];exact mul_dvd_mul_left _ hqu
      exact ih (Nat.mul_pos hq.pos hr) (List.all_eq_true.mp ht q
        (hQ q hq ((dvd_mul_right _ _).trans hh))) hh
    obtain ⟨a,ha,hh⟩ := of_decide_eq_true ht
    exact ⟨a,ha,hh.trans h⟩

end HerzogSchonheim.Exponents.Table
