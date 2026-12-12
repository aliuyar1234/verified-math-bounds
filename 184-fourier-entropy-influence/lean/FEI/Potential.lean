module

public import FEI.ReadOnce

/-! A substitution principle for arbitrary real outer functions. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b c d : Cube}

def potential (K : ℝ) (p : Law a) (f : Fn a) := total p f - K * deg (P p f)

theorem bound_iff {C : ℝ} {p : Law a} {f : Fn a} (hf : Boolean f) :
    Bound C p f ↔ potential (C * log 2) p f ≤
      cost (mean p f) - (C * log 2) * mean p f * (1 - mean p f) := by
  rw [Bound,← mul_le_mul_iff_left₀ (log_pos (show (1:ℝ) < 2 by norm_num)),
    Hplus_eq p hf,Delta,D_eq,V_eq,potential]
  constructor <;> intro h <;> linarith only [h]

theorem potential_sum (K : ℝ) (p : Law a) (f : Fn a) :
    potential K p f = ∑ s, P p f s * (-log (U p f s ^ 2) - K * a.size s) := by
  unfold potential total deg
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  ring

def affine (u v : ℝ) (f : Fn a) : Fn a := fun x => u * f x + v

theorem affine_mean (p : Law a) (f : Fn a) (u v : ℝ) :
    mean p (affine u v f) = u * mean p f + v := by
  unfold affine mean
  rw [U_affine,ite_eq_left rfl]

theorem potential_affine (K : ℝ) (p : Law a) {f : Fn a} (hf : Boolean f) (u v : ℝ) :
    potential K p (affine u v f) = ent ((u * mean p f + v)^2) +
      u^2 * (potential K p f - ent (mean p f ^ 2) - log (u^2) * (mean p f - mean p f ^ 2)) := by
  let L (F : Fn a) (s : a.X) := P p F s * (-log (U p F s ^ 2) - K * a.size s)
  let A := affine u v f
  have hnil (F : Fn a) : L F a.nil = ent (mean p F ^ 2) := by
    unfold L
    rw [size_nil,P,ν_nil,mean,ent]
    ring
  have hh (s : a.X) (hs : s ≠ a.nil) :
      L A s = u^2 * (L f s - log (u^2) * P p f s) := by
    unfold L A affine P
    rw [U_affine,ite_eq_right hs,add_zero,mul_pow]
    by_cases hu : u = 0
    · simp [hu]
    by_cases hz : U p f s = 0
    · simp [hz]
    rw [log_mul (pow_ne_zero _ hu) (pow_ne_zero _ hz)]
    ring
  have he (F : Fn a) : potential K p F = ∑ s, L F s := potential_sum _ _ _
  let Z := L A a.nil - u^2 * (L f a.nil - log (u^2) * P p f a.nil)
  have heq : ∑ s, L A s = u^2 * ((∑ s, L f s) - log (u^2) * ∑ s, P p f s) + Z := by
    have hz : (∑ s : a.X, if s = a.nil then Z else 0) = Z := by simp
    rw [← hz,mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hs : s = a.nil
    · rw [ite_eq_left hs,hs]
      unfold Z
      ring
    · rw [ite_eq_right hs,add_zero,hh s hs]
  rw [he,heq,P_mass p hf,he]
  unfold Z
  rw [hnil,hnil,show P p f a.nil = mean p f ^ 2 by rw [P,ν_nil,one_mul,mean]]
  unfold A
  rw [affine_mean]
  ring

theorem lit_values (p : Law bit) :
    mean p lit = p.val ∧ ∀ K, potential K p lit = cost p.val - K * p.val * (1 - p.val) := by
  have h₀ : mean p lit = p.val := by simp [mean,U,kernel,lit,nil]
  have h₁ : U p lit true = 1/2 := by norm_num [U,sum_bit,lit,kernel]
  refine ⟨h₀,?_⟩
  intro K
  rw [potential_sum,sum_bit]
  change P p lit bit.nil * _ + _ = _
  rw [P,P,ν_nil,show U p lit bit.nil = p.val from h₀,h₁]
  simp only [show U p lit false = p.val from h₀,ν,size,Bool.false_eq_true,ite_false,ite_true]
  rw [show (1/2:ℝ)^2 = (4:ℝ)⁻¹ by norm_num,log_inv,log_pow,cost,ent]
  push_cast
  ring

/-- Substitution preserves the joint law and decreases the entropy minus
K times the degree for every real observable. -/
structure Subst (K : ℝ) (p : Law a) (q : Law b) (φ : a.X → b.X) : Prop where
  law : ∀ F : Fn b, mean p (F ∘ φ) = mean q F
  le : ∀ F : Fn b, potential K p (F ∘ φ) ≤ potential K q F

def answer (f : Fn a) (x : a.X) : Bool := if f x = 1 then true else false
def outputLaw (p : Law a) {f : Fn a} (hf : Boolean f) : Law bit := ⟨mean p f, mean_bounds p hf⟩

theorem as_affine {f : Fn a} (hf : Boolean f) (F : Fn bit) :
    F ∘ answer f = affine (F true - F false) (F false) f := by
  funext x
  rcases hf x with h|h <;> simp [Function.comp,affine,answer,h]

theorem as_affine_bit (F : Fn bit) :
    F = affine (F true - F false) (F false) lit := by
  funext x
  cases x <;> simp [affine,lit]

theorem subst_bit {C : ℝ} {p : Law a} {f : Fn a} (hf : Boolean f) (h : Bound C p f) :
    Subst (a := a) (b := bit) (C * log 2) p (outputLaw p hf) (answer f) := by
  let q := outputLaw p hf
  have hm : mean q lit = mean p f := (lit_values q).1
  have hi : potential (C * log 2) p f ≤ potential (C * log 2) q lit := by
    rw [(lit_values q).2]
    exact (bound_iff hf).mp h
  constructor
  · intro F
    change mean p _ = mean q _
    conv_rhs => rw [as_affine_bit F]
    rw [as_affine hf,affine_mean,affine_mean,hm]
  · intro F
    change potential _ p _ ≤ potential _ q _
    conv_rhs => rw [as_affine_bit F]
    rw [as_affine hf,potential_affine _ p hf,potential_affine _ q Tree.leaf.boolean,hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub hi le_rfl) le_rfl) (sq_nonneg _))

end FEI
