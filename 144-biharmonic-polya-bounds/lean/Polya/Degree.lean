import Polya.Bernstein

namespace Polya

theorem bernstein_left {d j : ℕ} (hj : j ≤ d) (u : ℝ) :
    (1-u)*bern d j u = (d+1-j:ℕ)/(d+1:ℝ)*bern (d+1) j u := by
  have hc : (d.choose j:ℝ)*(d+1) = ((d+1).choose j:ℝ)*(d+1-j:ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq d j
  have he : d+1-j = d-j+1 := by omega
  rw [he] at hc
  unfold bern
  rw [he,pow_succ]
  field_simp
  linear_combination (1-u)*u^j*(1-u)^(d-j)*hc

theorem bernstein_right {d j : ℕ} (u : ℝ) :
    u*bern d j u = (j+1:ℝ)/(d+1:ℝ)*bern (d+1) (j+1) u := by
  have hc : (d+1:ℝ)*(d.choose j:ℝ) = ((d+1).choose (j+1):ℝ)*(j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d j
  unfold bern
  rw [pow_succ, Nat.add_sub_add_right]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*u^j*(1-u)^(d-j)*u) hc]

theorem bernstein_degree_step (d : ℕ) (u : ℝ) (L R : ℕ → ℝ) :
    (1-u)*(∑ j ∈ Finset.range (d+1), bern d j u * L j) +
    u*(∑ j ∈ Finset.range (d+1), bern d j u * R j) =
    ∑ j ∈ Finset.range (d+1),
      (((d+1-j:ℕ)/(d+1:ℝ)*bern (d+1) j u)*L j +
       ((j+1:ℝ)/(d+1:ℝ)*bern (d+1) (j+1) u)*R j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, ← mul_assoc, bernstein_left (by simpa using hj), bernstein_right]

end Polya

