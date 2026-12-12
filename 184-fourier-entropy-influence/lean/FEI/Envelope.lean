module

public import FEI.Pivotal

/-! Reduction of the higher-level pivotal loss to a scalar supporting
line in the squared coefficient ratio. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

def midSign (u v : Fn a) : Fn a := fun x => (sign v x + sign u x)/2

theorem diff_U (p : Law a) (u v : Fn a) (s : a.X) :
    U p (diff u v) s = (U p (sign v) s - U p (sign u) s)/2 := by
  rw [U_sign,U_sign]
  simp only [U,diff,sub_mul,sum_sub_distrib]
  ring

theorem mid_U (p : Law a) (u v : Fn a) (s : a.X) :
    U p (midSign u v) s = (U p (sign v) s + U p (sign u) s)/2 := by
  simp only [U,midSign,div_eq_mul_inv,mul_assoc]
  rw [← sum_add_distrib,Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  ring

theorem P_diff_nil (p : Law a) (u v : Fn a) :
    P p (diff u v) a.nil = (mean p v - mean p u)^2 := by
  rw [P,ν_nil,one_mul,diff_U,U_sign,U_sign,mean,mean]
  ring

theorem mid_mass (p : Law a) {u v : Fn a} (hu : Boolean u) (hv : Boolean v) :
    ∑ s, P p (midSign u v) s = 1 - pivotMass p u v := by
  rw [eq_sub_iff_add_eq,parseval_product,pivotMass]
  have he (x) : midSign u v x ^ 2 + diff u v x ^ 2 = 1 := by
    rcases hu x with h|h <;> rcases hv x with k|k <;> norm_num [midSign,sign,diff,h,k]
  unfold mean U
  rw [← sum_add_distrib]
  simp only [← add_mul,he,one_mul,kernel_sum,ite_true]

theorem bitVar_nn (x : Bias) : 0 ≤ bitVar x :=
  mul_nonneg (mul_nonneg (by norm_num) x.property.1) (sub_nonneg.mpr x.property.2)

def SupportsDrop (x : Bias) (c d : ℝ) :=
  ∀ l r : ℝ, pairDrop x l r ≤ bitVar x * (c*((r-l)/2)^2 + d*((r+l)/2)^2)

theorem pivotal_line {x : Bias} {c d : ℝ} (p : Law a) {u v : Fn a}
    (hu : Boolean u) (hv : Boolean v) (hd : SupportsDrop x c d) :
    nats (x,p) (mux u v) - ((1-x.val)*nats p u + x.val*nats p v) ≤
      bitVar x * (-G (mean p v - mean p u) +
        c * (pivotMass p u v - (mean p v - mean p u)^2) +
        d * (1 - pivotMass p u v - P p (midSign u v) a.nil)) := by
  rw [pivotal_entropy]
  have he (w : Fn a) : ∑ s, changeZero w 0 s = (∑ s, w s) - w a.nil := by
    simpa [sub_eq_add_neg] using sum_change w 0 id
  have he₁ : ∑ s, changeZero (P p (diff u v)) 0 s =
      pivotMass p u v - (mean p v - mean p u)^2 := by
    rw [he,parseval_product,P_diff_nil]; rfl
  have he₂ : ∑ s, changeZero (P p (midSign u v)) 0 s =
      1 - pivotMass p u v - P p (midSign u v) a.nil := by
    rw [he,mid_mass p hu hv]
  have he₀ : (∑ s : a.X, if s = a.nil then -G (mean p v - mean p u) else 0) =
      -G (mean p v - mean p u) := by simp
  conv_rhs => rw [← he₀,← he₁,← he₂,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro s _
  by_cases hs : s = a.nil
  · simp [hs,changeZero]
  simp only [changeZero,ite_eq_right hs,zero_add,P,diff_U,mid_U]
  linarith only [mul_le_mul_of_nonneg_left (hd (U p (sign u) s) (U p (sign v) s)) (ν_nn p s)]

theorem pivot_inequality {x : Bias} {c d k : ℝ} (p : Law a) {u v : Fn a}
    (hu : Boolean u) (hv : Boolean v) (hd : SupportsDrop x c d) (hd' : 0 ≤ d)
    (hs : -G (mean p v - mean p u) + c*(pivotMass p u v - (mean p v - mean p u)^2) +
      d*(1-pivotMass p u v) ≤ k*(pivotMass p u v - (mean p v - mean p u)^2)) :
    nats (x,p) (mux u v) - ((1-x.val)*nats p u + x.val*nats p v) ≤ k*J x p u v := by
  apply (pivotal_line p hu hv hd).trans
  rw [J,mul_left_comm k]
  apply mul_le_mul_of_nonneg_left _ (bitVar_nn x)
  linarith only [hs,mul_nonneg hd' (P_nn p (midSign u v) a.nil)]

end FEI
