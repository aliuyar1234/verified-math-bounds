import Dobrowolski.OrdinaryProfile

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent

theorem powerFactor_symm (z : K) (a b : ℕ) : powerFactor z a b = powerFactor z b a := by
  by_cases hab : a=b
  · subst b; rfl
  · unfold powerFactor
    rw [ite_eq_right hab,ite_eq_right (Ne.symm hab)]
    let P := overComplex (minpoly ℤ (z^a))
    let Q := overComplex (minpoly ℤ (z^b))
    change ‖P.resultant Q‖ = ‖Q.resultant P‖
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using congrArg norm (resultant_comm P Q P.natDegree Q.natDegree)

/-- The ordinary determinant inequality for arbitrary prime multiplicities. -/
theorem weighted_prime_determinant {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) (ps : Finset ℕ) (k : ℕ) (w : ℕ → ℕ)
    (hk : 0 < k) (hps : ∀ p ∈ ps, p.Prime) :
    let S : ℝ := k+∑ p ∈ ps, (w p:ℝ)
    let Q : ℝ := (k:ℝ)^2+∑ p ∈ ps, (w p:ℝ)^2
    let H : ℝ := k+∑ p ∈ ps, (w p:ℝ)*p
    2*k*(∑ p ∈ ps, (w p:ℝ)*log p)-Q*(log (minpoly ℤ z).natDegree+log S) ≤
      2*S*H*log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  let T := insert 1 ps
  let d := (minpoly ℤ z).natDegree
  let m (n : ℕ) := if n=1 then k else w n
  let G (a b : ℕ) := ((m a:ℝ)*(m b:ℝ))*log (powerFactor z a b)
  have h1 : 1 ∉ ps := fun hp => (hps 1 hp).ne_one rfl
  have hn : ∀ n ∈ T, 0 < n := by
    intro n hn
    obtain rfl | hp := mem_insert.mp hn
    · decide
    · exact (hps _ hp).pos
  have hm (p : ℕ) (hp : p ∈ ps) : m p = w p := ite_eq_right (hps _ hp).ne_one
  have hm₁ : m 1 = k := by simp [m]
  have hsum {R : Type} [AddCommMonoid R] (f : ℕ → R) :
      ∑ n : T, f n.val = f 1 + ∑ p ∈ ps, f p := by
    rw [← Finset.sum_subtype T (fun _ => Iff.rfl),Finset.sum_insert h1]
  have hS : ∑ i : T, m i.val = k+∑ p ∈ ps, w p := by
    rw [hsum m,hm₁]
    exact congrArg (k+·) (sum_congr rfl hm)
  have hQ : ∑ i : T, (m i.val:ℝ)^2 = (k:ℝ)^2+∑ p ∈ ps, (w p:ℝ)^2 := by
    rw [hsum (fun n => (m n:ℝ)^2),hm₁]
    exact congrArg ((k:ℝ)^2+·) (sum_congr rfl fun p hp => by rw [hm p hp])
  have hH : ∑ i : T, (m i.val:ℝ)*i.val = k+∑ p ∈ ps, (w p:ℝ)*p := by
    rw [hsum (fun n => (m n:ℝ)*n),hm₁,Nat.cast_one,mul_one]
    exact congrArg ((k:ℝ)+·) (sum_congr rfl fun p hp => by rw [hm p hp])
  have hG (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) : 0 ≤ G a b :=
    mul_nonneg (by positivity) (log_nonneg (powerFactor_ge_one hi hs (hn _ ha) (hn _ hb)))
  have he (p : ℕ) (hp : p ∈ ps) : (k:ℝ)*d*((w p:ℝ)*log p) ≤ G 1 p := by
    have hprime := hps p hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
    have hl := log_le_log (pow_pos hp0 d) (power_resultant_prime_lower hi hs hprime)
    rw [log_pow] at hl
    have hf : powerFactor z 1 p = ‖(overComplex (minpoly ℤ z)).resultant (overComplex (minpoly ℤ (z^p)))‖ := by
      unfold powerFactor
      rw [ite_eq_right hprime.ne_one.symm,pow_one]
    rw [show G 1 p = ((k:ℝ)*(w p:ℝ))*log (powerFactor z 1 p) by simp [G,hm₁,hm _ hp],hf]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)*w p by positivity)]
  have hgp : (k:ℝ)*d*(∑ p ∈ ps, (w p:ℝ)*log p) ≤ ∑ p ∈ ps, G 1 p := by
    rw [mul_sum]
    exact sum_le_sum he
  have hpg (p : ℕ) : G p 1 = G 1 p := by
    dsimp [G]
    rw [powerFactor_symm z p 1,mul_comm (m p:ℝ) (m 1:ℝ)]
  have low : (2*(k:ℝ)*d)*(∑ p ∈ ps, (w p:ℝ)*log p) ≤ ∑ i : T, ∑ j : T, G i.val j.val := by
    have hj (i : T) := hsum (G i.val)
    simp_rw [hj]
    rw [hsum (fun i => G i 1 + ∑ p ∈ ps, G i p)]
    simp only [sum_add_distrib,hpg]
    have h0 := hG 1 1 (mem_insert_self ..) (mem_insert_self ..)
    have hpp : 0 ≤ ∑ p ∈ ps, ∑ q ∈ ps, G p q :=
      sum_nonneg fun p hp => sum_nonneg fun q hq => hG p q (mem_insert_of_mem hp) (mem_insert_of_mem hq)
    linarith
  have H := ordinary_profile hi hz hs T hn (fun i => m i.val) (by rw [hS]; omega)
  dsimp only at H
  simp only [Nat.cast_mul] at H
  have H' := low.trans H
  rw [hS,hQ,hH] at H'
  have hd : 0 < (d:ℝ) := by exact_mod_cast minpoly.natDegree_pos hi
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  change _ ≤ (d:ℝ)*_*log ((d:ℝ)*((k+∑ p ∈ ps, w p : ℕ):ℝ)) + 2*((d:ℝ)*((k+∑ p ∈ ps, w p : ℕ):ℝ))*_*_ at H'
  rw [Nat.cast_add,log_mul hd.ne' (by positivity)] at H'
  apply (mul_le_mul_iff_right₀ hd).mp
  push_cast at H' ⊢
  change (d:ℝ)*(_-_* (log d+_)) ≤ _
  linarith only [H']

end Dobrowolski
