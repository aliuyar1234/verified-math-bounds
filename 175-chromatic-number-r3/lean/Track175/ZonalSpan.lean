module

public import Track175.Latitude
public import Track175.Orthogonal

@[expose] public section

/-! A finite Legendre expansion on the closed interval. We use its
reproducing formula to integrate families with a common degree bound. -/
noncomputable section
namespace Track175.Rotation
open Legendre MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

def north (g : Group3) := action g axis
def height (g : Group3) := coord axis axis g

theorem north_unit (g : Group3) : ‖north g‖ = 1 := by
  rw [north,LinearIsometryEquiv.norm_map,norm_axis]

theorem north_cont : Continuous north := orbit axis

theorem height_cont : Continuous height := coord_cont _ _

theorem unit_dot {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |⟪x,y⟫| ≤ 1 := by
  simpa only [hx,hy,one_mul] using abs_real_inner_le_norm x y

theorem height_bound (g : Group3) : |height g| ≤ 1 := unit_dot norm_axis (north_unit g)

theorem int_law {f : Group3 → ℝ} (hc : Continuous f) : Integrable f law :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coeff (f : ℝ → ℝ) (k : ℕ) :=
  (2*k+1:ℝ) * ∫ g, P (height g) k * f (height g) ∂law

theorem coeff_leg (m k : ℕ) :
    coeff (fun x => P x m) k = if k = m then (1:ℝ) else 0 := by
  change (2*k+1:ℝ) * (∫ g, P (coord axis axis g) k * P (coord axis axis g) m ∂law) = _
  rw [latitude (f := fun u => P u k * P u m) norm_axis norm_axis ((continuous_P k).mul (continuous_P m))]
  change (2*k+1:ℝ) * pairing k m = _
  split
  · subst k; exact normalized _
  · rename_i h
    rcases lt_or_gt_of_ne h with h|h
    · rw [orthogonal h,mul_zero]
    · rw [pairing_comm,orthogonal h,mul_zero]

inductive Span (n : ℕ) : (ℝ → ℝ) → Prop
  | leg (m : ℕ) (h : m ≤ n) : Span n (fun x => P x m)
  | add {f g} : Span n f → Span n g → Span n (fun x => f x + g x)
  | scale (a : ℝ) {f} : Span n f → Span n (fun x => a * f x)
  | eqv {f g} : Span n f → (∀ x, |x| ≤ 1 → f x = g x) → Span n g

namespace Span
variable {n m : ℕ} {f g : ℝ → ℝ}

theorem mono (hf : Span m f) (h : m ≤ n) : Span n f := by
  induction hf with
  | leg k hk => exact leg k (hk.trans h)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ ih => exact scale c ih
  | eqv _ he ih => exact ih.eqv he

theorem constant (c : ℝ) : Span n (fun _ => c) :=
  (scale c (leg 0 (Nat.zero_le n))).eqv (fun x _ => by simp [P])

theorem sub (hf : Span n f) (hg : Span n g) : Span n (fun x => f x - g x) :=
  (hf.add (scale (-1) hg)).eqv (fun x _ => by ring)

theorem timesX (hf : Span n f) : Span (n+1) (fun x => x * f x) := by
  induction hf with
  | leg k hk =>
    apply (scale (2*(k:ℝ)+1)⁻¹ ((scale (k+1:ℝ) (leg (k+1) (by omega))).add
      (scale (k:ℝ) (leg (k-1) (by omega))))).eqv
    intro x _
    rw [← step_all, mul_assoc,inv_mul_cancel_left₀ (by positivity)]
  | add _ _ h₁ h₂ => exact (h₁.add h₂).eqv (fun x _ => by ring)
  | scale c _ ih => exact (scale c ih).eqv (fun x _ => by ring)
  | eqv _ he ih => exact ih.eqv (fun x hx => by rw [he x hx])

theorem comp (hf : Span n f) : Continuous (fun g => f (height g)) := by
  induction hf with
  | leg k _ => exact (continuous_P k).comp height_cont
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ ih => exact continuous_const.mul ih
  | @eqv a b _ he ih =>
    rw [show (fun g => b (height g)) = fun g => a (height g) from
      funext fun g => (he _ (height_bound g)).symm]
    exact ih

theorem reproduce (hf : Span n f) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ k ∈ Finset.range (n+1), coeff f k * P x k = f x := by
  induction hf with
  | leg m hm =>
    simp only [coeff_leg,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq' _ m, ite_eq_left (Finset.mem_range.mpr (by omega))]
  | @add a b ha hb h₁ h₂ =>
    have he (k : ℕ) : coeff (fun x => a x + b x) k = coeff a k + coeff b k := by
      unfold coeff
      simp only [mul_add]
      have hi : Integrable (fun g => P (height g) k * a (height g)) law :=
        int_law (((continuous_P _).comp height_cont).mul ha.comp)
      have hj : Integrable (fun g => P (height g) k * b (height g)) law :=
        int_law (((continuous_P _).comp height_cont).mul hb.comp)
      rw [integral_add hi hj,mul_add]
    simp only [he,add_mul,Finset.sum_add_distrib,h₁,h₂]
  | @scale c a ha ih =>
    have he (k : ℕ) : coeff (fun x => c * a x) k = c * coeff a k := by
      simp only [coeff,mul_left_comm (P _ k) c,integral_const_mul,mul_left_comm _ c]
    simp only [he,mul_assoc,← Finset.mul_sum,ih]
  | @eqv a b _ he ih =>
    have h (k : ℕ) : coeff b k = coeff a k := by
      unfold coeff
      simp_rw [fun g => he _ (height_bound g)]
    simp only [h,ih, he x hx]

theorem of_coeff (h : ∀ x, |x| ≤ 1 →
    ∑ k ∈ Finset.range (n+1), coeff f k * P x k = f x) : Span n f := by
  suffices hh : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ n) →
      Span n (fun x => ∑ i ∈ s, coeff f i * P x i) from
    (hh (Finset.range (n+1)) (by simp)).eqv h
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using (constant (n := n) 0)
  | @insert k s hk ih =>
    intro h
    simp only [Finset.sum_insert hk]
    exact (scale _ (leg k (h k (Finset.mem_insert_self _ _)))).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Span
end Track175.Rotation
