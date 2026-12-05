import MinimumOverlap.BindingData
import MinimumOverlap.Dual.Prices.All

namespace MinimumOverlap.Certificate.Binding
open MinimumOverlap.Certificate.Dual

/-- The part shared by the two signed cap multipliers at positive lag `j`. -/
def commonWeight (j : ℕ) : ℤ :=
  let a := mu[500-j]?.getD 0
  let b := mu[500+j]?.getD 0
  max 0 (min a b) + min 0 (max a b)

def tentWeight (j i : ℕ) : ℕ := 24 - ((max i (j*24))-(min i (j*24)))

def foldedWeight (i : ℕ) : ℕ := if i=0 then 24 else 2*(24-i)

/-- Coefficient at one fine lag, in units of `1/(576 * denominator)`. -/
def initial (i : ℕ) : ℤ :=
  (mu[500]?.getD 0 - 250*theta)*foldedWeight i +
  ∑ j ∈ Finset.range 18, 2 * commonWeight (j+1) * tentWeight (j+1) i

def priceTwice : ℤ := ∑ k ∈ Finset.range 500,
  let j := k+1
  let a := mu[500-j]?.getD 0
  let b := mu[500+j]?.getD 0
  let c := if j ≤ 18 then commonWeight j else 0
  (if j=500 then 1 else 2) * (max 0 (a-c) + max 0 (b-c))

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem signs : 0 < denominator ∧ 0 ≤ theta ∧ (∀ i : Fin 501, 0 ≤ lambda[i.val]?.getD 0) := by decide +kernel

theorem cap_cost : 2*denominator*Dual.R2.cost = Dual.R2.scale * priceTwice := by decide +kernel

theorem initial_coefficients : ∀ i : Fin 456,
    denominator*576*(Dual.R2.base[i.val]?.getD 0) = Dual.R2.scale * initial i := by decide +kernel

/-- The checked lag program starts with the weights obtained from the two signed source lags. -/
theorem source_price (r : Strip) (hr : r ∈ Certificate.R2.central) (x : ℕ → ℝ)
    (hx : lagDomain x) (hlo : (r.lo:ℝ) ≤ centerValue x/576) (hhi : centerValue x/576 ≤ r.hi) :
    (priceTwice:ℝ)/ (2*denominator) +
      (∑ i : Fin 456, (initial i:ℝ)*x i)/(576*denominator) ≤ r.bound := by
  have H := Dual.R2.all_prices r hr x hx hlo hhi
  have hd : 0 < (denominator:ℝ) := by exact_mod_cast signs.1
  have hs : 0 < (Dual.R2.scale:ℝ) := by exact_mod_cast (show 0 < Dual.R2.scale by decide +kernel)
  have hC : (2:ℝ)*denominator*Dual.R2.cost = Dual.R2.scale*priceTwice := by exact_mod_cast cap_cost
  have hsiz : Dual.R2.base.toList.length = 456 := by decide +kernel
  let c (i : ℕ) : ℤ := Dual.R2.base[i]?.getD 0
  have E : Terms.eval (baseTerms Dual.R2.base.toList) x = ∑ i : Fin 456, (c i:ℝ)*x i := by
    simp only [Terms.eval,baseTerms,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    have he (i : Fin Dual.R2.base.toList.length) : Dual.R2.base.toList[i.val] = c i := by
      simp [c]
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => (c j:ℝ)*x j) Dual.R2.base.toList.length,Fin.sum_univ_eq_sum_range (fun j => (c j:ℝ)*x j) 456,hsiz]
  rw [E] at H
  have sumEq : (denominator:ℝ)*576*(∑ i : Fin 456, (c i:ℝ)*x i) =
      Dual.R2.scale*(∑ i : Fin 456, (initial i:ℝ)*x i) := by
    rw [Finset.mul_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    have e : (denominator:ℝ)*576*c i = Dual.R2.scale*initial i := by exact_mod_cast initial_coefficients i
    rw [← mul_assoc,← mul_assoc,e]
  field_simp [hd.ne']
  apply le_of_mul_le_mul_left (a := (Dual.R2.scale:ℝ)) _ hs
  nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hd.le (by norm_num : (0:ℝ) ≤ 1152)),hC,sumEq]

end MinimumOverlap.Certificate.Binding
