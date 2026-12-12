module

public import FEI.Path
public import FEI.Reveal

/-! Exact single-coordinate losses used in (E) and (E'). The masking
convention is the same at deterministic probabilities. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

def bitVar (x : Bias) := 4 * x.val * (1 - x.val)

theorem mux_U (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :
    U (x,p) (mux u v) (false,s) = (1-x.val)*U p u s + x.val*U p v s ∧
    U (x,p) (mux u v) (true,s) = (U p v s - U p u s)/2 := by
  rw [U_col (a := bit) x p (mux u v) false s,U_col (a := bit) x p (mux u v) true s]
  have h₀ : col p (mux u v) s false = U p u s := rfl
  have h₁ : col p (mux u v) s true = U p v s := rfl
  constructor <;> rw [U,sum_bit,h₀,h₁] <;> norm_num [kernel] <;> ring

theorem mux_pair_P (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :
    P (x,p) (mux u v) (false,s) + P (x,p) (mux u v) (true,s) =
      (1-x.val)*P p u s + x.val*P p v s := by
  rw [P,P,P,P,(mux_U x p u v s).1,(mux_U x p u v s).2]
  norm_num [ν]
  ring

theorem mux_diff_P (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :
    4 * P (x,p) (mux u v) (true,s) = bitVar x * P p (diff u v) s := by
  have hd : U p (diff u v) s = U p v s - U p u s := by
    simp only [U,diff,sub_mul,sum_sub_distrib]
  rw [P,P,(mux_U x p u v s).2,hd]
  norm_num [bitVar,ν]
  ring

def pivotMass (p : Law a) (u v : Fn a) :=
  mean p (a := a) (fun y => diff u v y ^ 2)
def J (x : Bias) (p : Law a) (u v : Fn a) :=
  bitVar x * (pivotMass p u v - (mean p v - mean p u)^2)

theorem mux_D (x : Bias) (p : Law a) (u v : Fn a) :
    D (x,p) (mux u v) = (1-x.val) * D p u + x.val * D p v + bitVar x * pivotMass p u v := by
  rw [D_eq,D_eq,D_eq,pivotMass,← parseval_product p (diff u v)]
  unfold deg
  rw [sum_pair,sum_bit,← sum_add_distrib,mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have ht := congrArg (fun z => 4*a.size s*z) (mux_pair_P x p u v s)
  simp only [size]
  norm_num
  linarith only [ht,mux_diff_P x p u v s]

theorem mux_V (x : Bias) (p : Law a) (u v : Fn a) :
    V (x,p) (mux u v) = (1-x.val) * V p u + x.val * V p v +
      bitVar x * (mean p v - mean p u)^2 := by
  have he : mean (x,p) (mux u v) = (1-x.val)*mean p u + x.val*mean p v :=
    (mux_U x p u v a.nil).1
  rw [V_eq,V_eq,V_eq,he,bitVar]
  ring

theorem pivotal_deficit (x : Bias) (p : Law a) (u v : Fn a) :
    Delta (x,p) (mux u v) - ((1-x.val) * Delta p u + x.val * Delta p v) = J x p u v := by
  rw [Delta,Delta,Delta,mux_D,mux_V,J]
  ring

theorem pivot_mean_le (p : Law a) {u v : Fn a} (hu : Boolean u) (hv : Boolean v) :
    |mean p v - mean p u| ≤ pivotMass p u v := by
  unfold mean pivotMass
  unfold mean U
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro y _
  rw [← sub_mul,abs_mul,abs_of_nonneg (kernel_mean_nn p y)]
  apply mul_le_mul_of_nonneg_right _ (kernel_mean_nn _ _)
  rcases hu y with h|h <;> rcases hv y with k|k <;> norm_num [diff,h,k]

theorem J_nonneg (x : Bias) (p : Law a) (u v : Fn a) : 0 ≤ J x p u v := by
  have hd : U p (diff u v) a.nil = mean p v - mean p u := by
    simp only [U,mean,diff,sub_mul,sum_sub_distrib]
  apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) x.property.1) (sub_nonneg.mpr x.property.2))
  rw [pivotMass,← parseval_product p (diff u v),← hd,sub_nonneg]
  have h := single_le_sum (f := P p (diff u v)) (fun s _ => P_nn p _ s) (mem_univ a.nil)
  simpa only [P,ν_nil,one_mul] using h

/-- Sufficient local estimate for removal of any chosen bit. -/
theorem remove_pivot (x : Bias) (p : Law a) {u v : Fn a} {C : ℝ}
    (hu : Bound C p u) (hv : Bound C p v)
    (hdrop : Hplus (x,p) (mux u v) -
      ((1-x.val)*Hplus p u + x.val*Hplus p v) ≤ C * J x p u v) :
    Bound C (x,p) (mux u v) := by
  rw [← pivotal_deficit] at hdrop
  unfold Bound at hu hv ⊢
  linarith only [hdrop,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr x.property.2),
    mul_le_mul_of_nonneg_left hv x.property.1]

def G (r : ℝ) := r^2 * log (r^2)

def atom (p : Law a) (f : Fn a) : Fn a := fun s =>
  if s = a.nil then 0 else -ν a p s * G (U p (sign f) s)

theorem nats_sum (p : Law a) (f : Fn a) : nats p f = ∑ s, atom p f s := by
  rw [nats,Hplus,div_mul_cancel₀ _ log2pos.ne']
  apply sum_congr rfl
  intro s _
  unfold atom
  split
  · rfl
  by_cases hn : ν a p s = 0
  · simp [P,hn]
  rw [P,show ν a p s / (ν a p s * U p (sign f) s ^ 2) = 1/(U p (sign f) s ^ 2) by
        rw [← mul_div_mul_left 1 _ hn,mul_one],one_div,log_inv,G]
  ring

def pairDrop (x : Bias) (l r : ℝ) :=
  (1-x.val)*G l + x.val*G r - G ((1-x.val)*l + x.val*r) - bitVar x * G ((r-l)/2)

/-- A zero-safe formula valid even when one or both slice coefficients vanish. -/
theorem pivotal_entropy (x : Bias) (p : Law a) (u v : Fn a) :
    nats (x,p) (mux u v) - ((1-x.val) * nats p u + x.val * nats p v) =
    ∑ s, if s = a.nil then -bitVar x * G (mean p v - mean p u)
      else ν a p s * pairDrop x (U p (sign u) s) (U p (sign v) s) := by
  have he : sign (mux u v) = mux (sign u) (sign v) := by
    funext ⟨z,y⟩
    cases z <;> simp [sign,mux]
  rw [nats_sum,nats_sum,nats_sum,sum_pair,sum_bit,← sum_add_distrib,
      mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  unfold atom
  by_cases hs : s = a.nil
  · subst s
    simp only [nil,ite_true,Prod.mk.injEq,reduceCtorEq,false_and,
      ite_false,he,(mux_U x p (sign u) (sign v) a.nil).2,U_sign]
    have hh : (2 * U p v a.nil - 2 * U p u a.nil)/2 = mean p v - mean p u := by
      unfold mean
      ring
    simp [ν,bitVar,hh]
  · have h₀ : (false,s) ≠ (bit ⊗ᶜ a).nil := by simp [nil,hs]
    have h₁ : (true,s) ≠ (bit ⊗ᶜ a).nil := by simp [nil]
    rw [ite_eq_right h₀,ite_eq_right h₁,ite_eq_right hs,ite_eq_right hs,
      ite_eq_right hs,he,(mux_U x p (sign u) (sign v) s).1,(mux_U x p (sign u) (sign v) s).2]
    simp only [pairDrop,ν,bitVar,Bool.false_eq_true,ite_true,ite_false]
    ring

end FEI
