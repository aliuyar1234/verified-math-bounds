module

public import FEI.Entropy

@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube}

/-- Read-once formulas over AND and negation. OR is available by De Morgan. -/
inductive Formula : ∀ {a : Cube}, Fn a → Prop
  | leaf : Formula lit
  | const (a : Cube) (v : ℝ) (hv : v = 0 ∨ v = 1) : Formula (a := a) (fun _ => v)
  | and {a b : Cube} {f : Fn a} {g : Fn b} : Formula f → Formula g → Formula (f ⊗ₓ g)
  | not {a : Cube} {f : Fn a} : Formula f → Formula (neg f)

theorem Tree.formula {f : Fn a} (hf : Tree f) : Formula f := by
  induction hf with
  | leaf => exact Formula.leaf
  | const a v h => exact Formula.const a v h
  | and _ _ ih ig => exact ih.and ig
  | or _ _ ih ig => exact (ih.not.and ig.not).not

theorem Formula.boolean {f : Fn a} (hf : Formula f) : Boolean f := by
  induction hf with
  | leaf => exact Tree.leaf.boolean
  | const _ _ h => exact fun _ => h
  | and _ _ ih ig => exact ih.tensor ig
  | not _ ih => exact ih.neg

theorem Bound.const (C : ℝ) (p : Law a) (v : ℝ) (hv : v = 0 ∨ v = 1) :
    Bound C p (fun _ => v) := by
  let f : Fn a := fun _ => v
  have he (s : a.X) (hs : s ≠ a.nil) : P p (sign f) s = 0 := by
    change P (a := a) p (fun _ => 2 * v - 1) s = 0
    rw [P,U_const,ite_eq_right hs]; ring
  have hD : D p f = 0 := by
    apply sum_eq_zero
    intro s _
    by_cases h : s = a.nil
    · simp [h]
    · rw [he s h,mul_zero]
  have hV : V p f = 0 := by
    rw [V_eq,mean]
    unfold f
    rw [U_const,ite_eq_left rfl]
    rcases hv with rfl|rfl <;> norm_num
  have hH : Hplus p f = 0 := by
    rw [Hplus, sum_eq_zero, zero_div]
    intro s _
    split
    · rfl
    next hs => rw [he s hs,zero_mul]
  change Hplus p f ≤ C * (D p f - V p f)
  rw [hH,hD,hV,sub_zero,mul_zero]

theorem Bound.lit (C : ℝ) (p : Law bit) : Bound C p FEI.lit := by
  have h₀ : mean p FEI.lit = p.val := by simp [mean,U,kernel,FEI.lit,nil]
  have h₁ : P p (sign FEI.lit) true = ν bit p true := by
    rw [P,U_sign]
    norm_num [U,sum_bit,FEI.lit,kernel,nil]
  have hd : D p FEI.lit = V p FEI.lit := by
    rw [V_eq,h₀,D,deg,sum_bit,h₁]
    simp [size,ν]
  have hh : Hplus p FEI.lit = 0 := by
    rw [Hplus,sum_bit]
    by_cases h : ν bit p true = 0
    · simp [nil,h₁,h]
    · simp [nil,h₁,div_self h]
  rw [Bound,Delta,hd,hh,_root_.sub_self,mul_zero]

theorem Bound.neg {C : ℝ} {p : Law a} {f : Fn a} (hf : Bound C p f) :
    Bound C p (FEI.neg f) := by
  rw [Bound,(neg_product p f).1,(neg_product p f).2]
  exact hf

theorem formula_bound {C : ℝ} (hC : log 4 + 4 ≤ C * log 2)
    {f : Fn a} (hf : Formula f) (p : Law a) : Bound C p f := by
  induction hf with
  | leaf => exact Bound.lit C p
  | const _ v h => exact Bound.const C p v h
  | and hl hr ih ig =>
    obtain ⟨p,q⟩ := p
    exact Bound.tensor hC hl.boolean hr.boolean (ih p) (ig q)
  | not _ ih => exact (ih p).neg

theorem read_once_sharp {f : Fn a} (hf : Formula f) (p : Law a) :
    Hplus p f ≤ (2 + 4/log 2) * (D p f - V p f) := by
  apply formula_bound _ hf p
  rw [log_four,add_mul,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem read_once_product {f : Fn a} (hf : Formula f) (p : Law a) :
    Hplus p f ≤ (35/4) * (D p f - V p f) := by
  apply formula_bound _ hf p
  rw [log_four]
  linarith [log_two_gt_d9]

end FEI
