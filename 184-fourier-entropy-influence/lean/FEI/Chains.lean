module

public import FEI.Forest
public import FEI.FairScalar
public import FEI.Threshold

/-! Fair entropy of nested AND/OR chains. The dominant fresh weight
makes these positive thresholds at every arity. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube}

theorem mean_fair (f : Fn a) : mean (fair a) f = avg f := by rw [mean,U_fair,hat_nil]

theorem H_split (f : Fn a) :
    H f * log 2 = Hplus (fair a) f * log 2 + ent ((2*avg f - 1)^2) := by
  have he (c : Cube) (s : c.X) : ν c (fair c) s = 1 := by
    induction c with
    | unit => rfl
    | bit => cases s <;> norm_num [ν,fair]
    | pair a b ha hb => obtain ⟨s,t⟩ := s; simp [ν,fair,ha,hb]
  have h₂ : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [H,Hplus,P_fair,div_mul_cancel₀ _ h₂,div_mul_cancel₀ _ h₂]
  have hi : (∑ s : a.X, if s = a.nil then ent ((2*avg f - 1)^2) else 0) =
      ent ((2*avg f - 1)^2) := by simp
  rw [← hi,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil
  · have Hs : power (sign f) a.nil = (2 * avg f - 1)^2 := by
      rw [power,hat_nil]
      unfold sign
      rw [avg_sub,avg_mul,avg_const]
    simp [hs,Hs,ent]
  · simp [hs,he,log_inv]

theorem H_neg (f : Fn a) : H (neg f) = H f := by
  apply mul_right_cancel₀ (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [H_split,H_split,(neg_product _ _).1,avg_neg,show (2*(1-avg f)-1)^2 = (2*avg f-1)^2 by ring]

theorem H_total {f : Fn a} (hf : Boolean f) :
    H f * log 2 = 4 * (total (fair a) f - cost (avg f)) + ent ((2*avg f - 1)^2) := by
  rw [H_split,Hplus_eq _ hf,mean_fair]

theorem H_lit : H lit = 0 := by
  rw [H,sum_bit]
  norm_num [power,hat,avg_bit,χ,sign,lit]

theorem tensor_fair {f : Fn a} {l : Fn b} (hf : Boolean f) (hl : Boolean l)
    (havg : avg l = 1/2) (hH : H l = 0) :
    H (f ⊗ₓ l) * log 2 = H f * log 2 / 2 + toll (avg f) := by
  have ht := H_total hl
  rw [havg,hH,zero_mul,show (2*(1/2:ℝ)-1)^2 = 0 by norm_num] at ht
  have h₂ : ent 0 = 0 := by simp [ent]
  rw [h₂] at ht
  have ht' : total (fair b) l = cost (1/2) := by linarith
  rw [H_total (hf.tensor hl),H_total hf,avg_tensor,fair,total_tensor _ _ hf hl,
    mean_fair,mean_fair,havg,ht',toll]
  rw [show (2*(avg f*(1/2))-1)^2 = (1-avg f)^2 by ring,
    show (2*avg f-1)^2 = (1-2*avg f)^2 by ring]
  unfold cost
  rw [ent_mul,show (avg f)^2 = avg f*avg f by ring,ent_mul,log_four]
  have hc : ent (1/2) = log 2 / 2 := by
    rw [ent,one_div,log_inv]
    ring
  rw [hc]
  ring

theorem fair_add_literal {f : Fn a} {l : Fn b} (hf : Boolean f) (hl : Boolean l)
    (havg : avg l = 1/2) (hH : H l = 0) (hI : I l = 1)
    (ih : H f ≤ 4.878 * I f) : H (f ⊗ₓ l) ≤ 4.878 * I (f ⊗ₓ l) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_mul_le_mul_right _ h₂
  rw [tensor_fair hf hl havg hH,and_I hf hl,havg,hI]
  linarith only [mul_le_mul_of_nonneg_right ih h₂.le,toll_le hf.bounds.1 hf.bounds.2]

inductive Chain : ∀ {a : Cube}, Fn a → Prop
  | leaf : Chain lit
  | and {a : Cube} {f : Fn a} : Chain f → Chain (f ⊗ₓ lit)
  | or {a : Cube} {f : Fn a} : Chain f → Chain (join f lit)

theorem Chain.tree {f : Fn a} (hf : Chain f) : Tree f := by
  induction hf with
  | leaf => exact Tree.leaf
  | and _ ih => exact ih.and Tree.leaf
  | or _ ih => exact ih.or Tree.leaf

theorem Chain.threshold {f : Fn a} (hf : Chain f) : PositiveThreshold f := by
  induction hf with
  | leaf =>
    refine ⟨_,1,Score.single 1 (by norm_num),?_⟩
    intro x
    cases x <;> norm_num [lit]
  | and _ ih => exact ih.extend_lit.1
  | or _ ih => exact ih.extend_lit.2

theorem chain_ordinary {f : Fn a} (hf : Chain f) : H f ≤ 4.878 * I f := by
  induction hf with
  | leaf => rw [H_lit,literal.2.1]; norm_num
  | and h ih => exact fair_add_literal h.tree.boolean Tree.leaf.boolean literal.1 H_lit literal.2.1 ih
  | or h ih =>
    rw [join,H_neg,(neg_stats _).2]
    apply fair_add_literal h.tree.boolean.neg Tree.leaf.boolean.neg
    · rw [avg_neg,literal.1]; norm_num
    · rw [H_neg,H_lit]
    · rw [(neg_stats _).2,literal.2.1]
    · rw [H_neg,(neg_stats _).2]; exact ih

theorem chain_bounds {f : Fn a} (hf : Chain f) (p : Law a) :
    PositiveThreshold f ∧ Hplus p f ≤ (35/4) * (D p f - V p f) ∧
    H f ≤ fairConstant * I f ∧ (0 < I f → H f < 4.88 * I f) := by
  have hh := (chain_ordinary hf).trans
    (mul_le_mul_of_nonneg_right fair_constant_bounds.1 (I_nn f))
  exact ⟨hf.threshold,read_once_product hf.tree.formula p,hh,
    fun hi => hh.trans_lt (mul_lt_mul_of_pos_right fair_constant_bounds.2 hi)⟩
end FEI
