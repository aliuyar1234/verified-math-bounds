module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Positivity

/-! # The two actions on the regular representation -/

@[expose] public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def L : G →* Matrix G G ℝ where
  toFun g := of fun x y => if x = g*y then (1:ℝ) else 0
  map_one' := by ext x y;simp [Matrix.one_apply]
  map_mul' g h := by ext x y;simp [Matrix.mul_apply, mul_assoc]

noncomputable def R : G →* Matrix G G ℝ where
  toFun g := of fun x y => if x*g = y then (1:ℝ) else 0
  map_one' := by ext x y;simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.of_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,mem_univ,ite_true,mul_assoc]

theorem L_apply (g x y : G) : L g x y = if x = g*y then (1:ℝ) else 0 := rfl
theorem R_apply (g x y : G) : R g x y = if x*g = y then (1:ℝ) else 0 := rfl

theorem commute_LR (g h : G) : L g * R h = R h * L g := by
  ext x y
  simp only [Matrix.mul_apply,L_apply,R_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,mem_univ,ite_true]
  rw [Finset.sum_eq_single (g⁻¹*x)]
  · simp [mul_assoc,inv_mul_eq_iff_eq_mul]
  · intro j _ hj
    rw [ite_eq_right (show x ≠ g*j from fun he => hj (inv_mul_eq_iff_eq_mul.mpr he).symm)]
  simp

theorem L_trace {g : G} (h : g ≠ 1) : (L g).trace = 0 := by
  have he (x : G) : x ≠ g*x := fun hx => h (mul_right_cancel (hx.symm.trans (one_mul x).symm))
  simp [Matrix.trace,L_apply,he]

theorem L_sum (x y : G) : (∑ g : G, L g) x y = 1 := by
  rw [Matrix.sum_apply]
  simp [L_apply,← div_eq_iff_eq_mul]

noncomputable def average (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Matrix G G ℝ :=
  (Fintype.card G:ℝ)⁻¹ • ∑ g : G, L g

theorem average_mul (g : G) : average G * L g = average G := by
  unfold average
  rw [smul_mul_assoc,Finset.sum_mul]
  simp_rw [← map_mul]
  exact congrArg ((Fintype.card G:ℝ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulRight g) (fun u => L u))

theorem mul_average (g : G) : L g * average G = average G := by
  unfold average
  rw [mul_smul_comm,Finset.mul_sum]
  simp_rw [← map_mul]
  exact congrArg ((Fintype.card G:ℝ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun u => L u))

theorem universal {M : Matrix G G ℝ} (h : ∀ g, M * L g = M) : M * average G = M := by
  rw [average,mul_smul_comm,Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀]
  positivity

theorem average_self (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    average G * average G = average G :=
  universal average_mul

theorem average_trace (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (average G).trace = 1 := by
  unfold average
  rw [Matrix.trace_smul,Matrix.trace_sum,Finset.sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [map_one,trace_one,smul_eq_mul,inv_mul_cancel₀]
    positivity
  exact fun g _ h => L_trace h

theorem scalar_forces_zero [IsSimpleGroup G] {P : Matrix G G ℝ} {z : G}
    (hc : ∀ g, P * L g = L g * P) (ha : P * average G = 0)
    (hz : z*z = 1) (hn : ∃ x, x*z*x⁻¹ ≠ z) (hs : P * L z = P ∨ P * L z = -P) : P = 0 := by
  let K : Subgroup G := {
    carrier := {g | P * L g = P}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh
      change P * L (g*h) = P
      rw [map_mul,← mul_assoc,show P * L g = P from hg]
      exact hh
    inv_mem' := by
      intro g hg
      exact (congrArg (· * L g⁻¹) (show P * L g = P from hg)).symm.trans
        (by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]) }
  have move (x y : G) : P * L (x*y*x⁻¹) = L x * (P * L y) * L x⁻¹ := by
    rw [map_mul,map_mul,← mul_assoc,← mul_assoc,hc x,mul_assoc (L x) P]
  have hK : K.Normal := ⟨by
    intro g hg x
    change P * L (x*g*x⁻¹) = P
    rw [move,show P * L g = P from hg,← hc, mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]⟩
  have hnK : K ≠ ⊥ := by
    obtain ⟨x,hx⟩ := hn
    have hu : x*z*x⁻¹*z ∈ K := by
      change P * L (x*z*x⁻¹*z) = P
      rw [map_mul,← mul_assoc,move]
      have he : L x * P * L x⁻¹ = P := by
        rw [← hc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      rcases hs with hs | hs
      · rw [hs,he,hs]
      rw [hs,mul_neg,neg_mul,he,neg_mul,hs,neg_neg]
    intro he
    rw [he,Subgroup.mem_bot] at hu
    exact hx (mul_right_cancel (hu.trans hz.symm))
  have hk := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left hnK
  exact (universal (M := P) (fun g => show g ∈ K by rw [hk];trivial)).symm.trans ha

end HerzogSchonheim.Involution
