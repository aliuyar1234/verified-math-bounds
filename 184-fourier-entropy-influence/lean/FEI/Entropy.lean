module

public import FEI.Product
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube}

/-- Corrected entropy in nats, all masks, including the empty one. -/
def total (p : Law a) (f : Fn a) := ∑ s, -P p f s * log (U p f s ^ 2)
def ent (x : ℝ) := -x * log x
def cost (x : ℝ) := 2 * x * ent x + log 4 * x * (1-x)

theorem ent_mul (x y : ℝ) : ent (x*y) = y * ent x + x * ent y := by
  by_cases hx : x = 0
  · simp [hx,ent]
  by_cases hy : y = 0
  · simp [hy,ent]
  unfold ent
  rw [log_mul hx hy]
  ring

theorem ent_le {x : ℝ} (hx : 0 ≤ x) : ent x ≤ 1 - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,ent]
  have hi := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hi
  have hh := mul_le_mul_of_nonneg_left hi h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at hh
  unfold ent
  linarith

theorem total_tensor (p : Law a) (q : Law b) {f : Fn a} {g : Fn b}
    (hf : Boolean f) (hg : Boolean g) :
    total (p,q) (f ⊗ₓ g) = mean q g * total p f + mean p f * total q g := by
  rw [← P_mass p hf,← P_mass q hg]
  unfold total
  rw [sum_pair,mul_comm (∑ t, P q g t),sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [P_tensor,U_tensor]
  change -(P p f s * P q g t) * _ = _
  by_cases hs : U p f s = 0
  · simp [P,hs]
  by_cases ht : U q g t = 0
  · simp [P,ht]
  rw [mul_pow,log_mul (pow_ne_zero _ hs) (pow_ne_zero _ ht)]
  ring

theorem U_sign (p : Law a) (f : Fn a) (s : a.X) :
    U p (sign f) s = 2 * U p f s + if s = a.nil then -1 else 0 := by
  unfold sign
  simp only [sub_eq_add_neg, U_affine]

theorem P_sign (p : Law a) (f : Fn a) (s : a.X) (hs : s ≠ a.nil) :
    P p (sign f) s = 4 * P p f s := by
  rw [P,U_sign,ite_eq_right hs,P]; ring

theorem D_eq (p : Law a) (f : Fn a) : D p f = 4 * deg (P p f) :=
  deg_scale _ (P_sign p f)

theorem V_eq (p : Law a) (f : Fn a) : V p f = 4 * mean p f * (1 - mean p f) := by
  rw [V,P,ν_nil,U_sign,ite_eq_left rfl,mean]
  ring

theorem D_tensor (p : Law a) (q : Law b) {f : Fn a} {g : Fn b}
    (hf : Boolean f) (hg : Boolean g) :
    D (p,q) (f ⊗ₓ g) = mean q g * D p f + mean p f * D q g := by
  rw [D_eq,P_tensor,deg_tensor,P_mass p hf,P_mass q hg,D_eq,D_eq]
  ring

theorem Delta_tensor (p : Law a) (q : Law b) {f : Fn a} {g : Fn b}
    (hf : Boolean f) (hg : Boolean g) :
    Delta (p,q) (f ⊗ₓ g) = mean q g * Delta p f + mean p f * Delta q g +
      4 * mean p f * mean q g * (1 - mean p f) * (1 - mean q g) := by
  unfold Delta
  rw [D_tensor p q hf hg,V_eq,V_eq,V_eq,mean_tensor]
  ring

private theorem log_term (v u : ℝ) :
    v*u^2 * log (v / (v*u^2)) = -(v*u^2) * log (u^2) := by
  by_cases hv : v = 0
  · simp [hv]
  rw [show v / (v*u^2) = (u^2)⁻¹ by
        rw [← one_div,← mul_div_mul_left 1 (u^2) hv,mul_one],log_inv]
  ring

theorem Hplus_eq (p : Law a) {f : Fn a} (hf : Boolean f) :
    Hplus p f * log 2 = 4 * (total p f - cost (mean p f)) := by
  let L : Fn a := fun s => -P p f s * log (U p f s ^ 2) - log 4 * P p f s
  have hL : ∑ s, L s = total p f - log 4 * mean p f := by
    unfold L
    rw [sum_sub_distrib,← mul_sum,P_mass p hf]
    rfl
  have h₀ : L a.nil = 2 * mean p f * ent (mean p f) - log 4 * mean p f ^ 2 := by
    unfold L
    rw [P,ν_nil,one_mul,log_pow,mean,ent]
    push_cast
    ring
  have ht : (∑ s, if s = a.nil then 0 else
        P p (sign f) s * log (ν a p s / P p (sign f) s)) + 4 * L a.nil =
      4 * ∑ s, L s := by
    have he : (∑ s, if s = a.nil then 4 * L s else 0) = 4 * L a.nil := by simp
    rw [← he,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : s = a.nil
    · simp [hs]
    rw [ite_eq_right hs,ite_eq_right hs,add_zero]
    simp only [P,log_term,U_sign,ite_eq_right hs,add_zero]
    unfold L P
    by_cases h : U p f s = 0
    · simp [h]
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,
      log_mul (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero _ h)]
    ring
  rw [Hplus,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [h₀,hL] at ht
  unfold cost
  linarith only [ht]

theorem neg_product (p : Law a) (f : Fn a) :
    Hplus p (neg f) = Hplus p f ∧ Delta p (neg f) = Delta p f := by
  have h : P p (sign (neg f)) = P p (sign f) := by
    funext s
    rw [P,P,U_sign,U_sign,U_neg]
    split <;> ring
  simp only [Hplus,Delta,D,V,h,and_self]

theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  ring

theorem cost_bound {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    y * cost x + x * cost y - cost (x*y) ≤
      (log 4 + 4) * x * y * (1-x) * (1-y) := by
  have h₁ := mul_le_mul_of_nonneg_left (ent_le hx)
    (show 0 ≤ 2*x*y*(1-y) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hy'))
  have h₂ := mul_le_mul_of_nonneg_left (ent_le hy)
    (show 0 ≤ 2*x*y*(1-x) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hx'))
  unfold cost
  rw [ent_mul]
  linarith only [h₁,h₂]

theorem Bound.tensor {C : ℝ} {p : Law a} {q : Law b} {f : Fn a} {g : Fn b}
    (hC : log 4 + 4 ≤ C * log 2) (hf : Boolean f) (hg : Boolean g)
    (h₁ : Bound C p f) (h₂ : Bound C q g) : Bound C (p,q) (f ⊗ₓ g) := by
  obtain ⟨hl,hu⟩ := mean_bounds p hf
  obtain ⟨hl',hu'⟩ := mean_bounds q hg
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  have he := mul_le_mul_of_nonneg_right h₁ hlog.le
  have he' := mul_le_mul_of_nonneg_right h₂ hlog.le
  rw [Hplus_eq p hf] at he
  rw [Hplus_eq q hg] at he'
  have hc := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ mean p f * mean q g * (1-mean p f) * (1-mean q g) from
      mul_nonneg (mul_nonneg (mul_nonneg hl hl') (sub_nonneg.mpr hu)) (sub_nonneg.mpr hu'))
  unfold Bound
  apply le_of_mul_le_mul_right _ hlog
  rw [Hplus_eq _ (hf.tensor hg),total_tensor p q hf hg,mean_tensor,Delta_tensor p q hf hg]
  linarith only [mul_le_mul_of_nonneg_left he hl',mul_le_mul_of_nonneg_left he' hl,
    cost_bound hl hu hl' hu',hc]

end FEI
