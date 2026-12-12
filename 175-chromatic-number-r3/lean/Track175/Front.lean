module

public import Track175.OriginInterval
public import Track175.Series

@[expose] public section

namespace Track175.Record
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def fee (q : Term) := curvatureCharge q.1 q.2

theorem front_check : addUp (addUp (addUp fee)) chunks ≤ 104000000000000 := by decide +kernel

noncomputable section

theorem add_near {α : Type} {v : ℝ → α → ℝ} {a : α → ℕ} {t : ℝ}
    (h : ∀ q, |v t q - v 0 q| ≤ (a q:ℝ)*t^2) (qs : List α) :
    |addUp (v t) qs - addUp (v 0) qs| ≤ (↑(addUp a qs):ℝ)*t^2 := by
  induction qs with
  | nil => simp [addUp]
  | cons q qs ih =>
    rw [addUp, addUp, addUp, Nat.cast_add, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h q) ih)

theorem term_near {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (q : Term) :
    |valueOf t q - valueOf 0 q| ≤ (fee q:ℝ)*t^2 := by
  rw [valueOf, valueOf, ← mul_sub, abs_mul]
  have h := mul_le_mul_of_nonneg_left (q.1.near ht hu) (abs_nonneg (q.2:ℝ))
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (curvature_charge q.1 q.2) (sq_nonneg _))

theorem front {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 49/500) : 0 ≤ witness t := by
  have h1 := add_near (v := valueOf) (term_near ht (by linarith))
  have h2 := add_near (v := fun t => addUp (valueOf t)) h1
  have he := add_near (v := fun t => addUp (addUp (valueOf t))) h2 chunks
  rw [← sum_value, ← sum_value] at he
  have hb : (↑(addUp (addUp (addUp fee)) chunks):ℝ) ≤ 104000000000000 := by
    exact_mod_cast front_check
  have hd := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))).1
  have hz := origin
  rw [witness, cos_zero] at hz
  have hc := one_sub_sq_div_two_le_cos (x := t)
  have hh := pow_le_pow_left₀ ht hu 2
  rw [witness]
  linarith only [hz, hd, hc, hh]

end
end Track175.Record
