module

public import Track175.Latitude
public import Track175.Parity

@[expose] public section

noncomputable section
namespace Track175.Rotation
open Legendre Bessel MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem reflected_P (u : ℝ) (n : ℕ) : P (-u) n = (-1:ℝ)^n * P u n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h k =>
    rw [P_step,P_step,h,k,pow_succ,pow_succ,pow_succ]
    ring

theorem phase_split (n : ℕ) (u v : ℝ) :
    cos (u-v) + (-1:ℝ)^n * cos (u+v) = 2*phase n u*phase n v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [phase,cos_sub,cos_add]; ring
  | one => simp [phase,cos_sub,cos_add]; ring
  | more n h _ => rw [phase_two,phase_two,pow_add]; norm_num; linarith

theorem cosine_shifted (n : ℕ) (u v : ℝ) :
    (∫ g, P (coord axis axis g) n * cos (u-v*coord axis axis g) ∂law) =
      phase n u * j n v := by
  let f (z : ℝ) := P z n * cos (u - v*z)
  have hc : Continuous f := (continuous_P _).mul (by fun_prop)
  have he := radial_mean (fun z => f ⟪axis,z⟫) (norm_neg axis)
  simp only [mean,map_neg,inner_neg_right] at he
  let q := coord axis axis
  change (∫ g, f (-q g) ∂law) = ∫ g, f (q g) ∂law at he
  have hq : Continuous q := coord_cont _ _
  have hi : Integrable (fun g => f (q g)) law :=
    (hc.comp hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun g => f (-q g)) law :=
    (hc.comp hq.neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk (z : ℝ) : f z + f (-z) = (2 * phase n u) * integrand v n z := by
    unfold f integrand
    rw [reflected_P,mul_neg,sub_neg_eq_add,← mul_assoc, mul_comm ((-1:ℝ)^n) (P z n)]
    linarith only [congrArg (fun x => P z n * x) (phase_split n u (v*z))]
  have hh : (∫ g, f (q g) ∂law) + (∫ g, f (-q g) ∂law) = (2*phase n u)*j n v := by
    rw [← integral_add hi hj]
    simp_rw [hk]
    rw [integral_const_mul,show q = coord axis axis from rfl,bessel_average norm_axis norm_axis]
  rw [he] at hh
  change (∫ g, f (q g) ∂law) = _
  linarith

end Track175.Rotation
