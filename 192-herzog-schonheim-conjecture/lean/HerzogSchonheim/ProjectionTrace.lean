module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Integer traces on invariant subspaces of an involution -/

public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {P Z : Matrix I I ℝ}

theorem projection (h : P * P = P) :
    (∃ d : ℕ, P.trace = d) ∧ (P.trace = 0 → P = 0) := by
  have he : IsIdempotentElem P.toLin' := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = Matrix.toLinAlgEquiv' P
    rw [← map_mul,h]
  rw [← Matrix.trace_toLin'_eq]
  refine ⟨⟨_,(LinearMap.IsIdempotentElem.isProj_range P.toLin' he).trace⟩,fun ht => ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  exact (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).mp ht

theorem minus_part (h : P * P = P) (hz : Z * Z = 1) (hc : P * Z = Z * P) :
    let Q := (1/2:ℝ) • (P - P * Z)
    Q * Q = Q ∧ Q.trace = (P.trace - (P * Z).trace)/2 := by
  intro Q
  unfold Q
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_sub,← mul_assoc,h,
      mul_assoc P Z P,← hc,← mul_assoc,h,← mul_assoc (P * Z) P Z,
      mul_assoc P Z P,← hc,← mul_assoc,h,mul_assoc P Z Z,hz,mul_one]
    module
  rw [trace_smul,trace_sub,smul_eq_mul]
  ring

theorem involution_trace (h : P * P = P) (hz : Z * Z = 1) (hc : P * Z = Z * P) :
    ∃ t : ℤ, (P * Z).trace = t ∧ -(P.trace) ≤ t ∧ (t:ℝ) ≤ P.trace ∧
      ((t:ℝ) = P.trace → P * Z = P) ∧ ((t:ℝ) = -P.trace → P * Z = -P) := by
  obtain ⟨⟨d,hd⟩,_⟩ := projection h
  obtain ⟨ha,he⟩ := minus_part h hz hc
  obtain ⟨⟨a,hta⟩,hza⟩ := projection ha
  obtain ⟨hb,hf⟩ := minus_part (Z := -Z) h (by rw [neg_mul_neg,hz]) (by rw [neg_mul,mul_neg,hc])
  obtain ⟨⟨b,htb⟩,hzb⟩ := projection hb
  rw [htb,mul_neg,trace_neg] at hf
  rw [hta] at he
  have ht : (P * Z).trace = ((d:ℤ)-2*a:ℤ) := by push_cast;linarith
  refine ⟨_,ht,by linarith [Nat.cast_nonneg (α := ℝ) b],by linarith [Nat.cast_nonneg (α := ℝ) a],?_,?_⟩
  · intro h'
    have hh := hza (by rw [hta];linarith)
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))).symm
  intro h'
  have hh := hzb (by rw [htb];linarith)
  rw [mul_neg] at hh
  simpa using congrArg Neg.neg (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))).symm

end HerzogSchonheim.Involution
