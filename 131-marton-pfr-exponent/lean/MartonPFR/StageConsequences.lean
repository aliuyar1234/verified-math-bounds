import MartonPFR.DiagramModels
import MartonPFR.PairSamples
import MartonPFR.R5Curves

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
noncomputable section

theorem DiagramLicenses.larger_general {G : Type} [Fintype G] [AddCommGroup G]
    {τ : StdSimplex ℝ G → ℝ} {a b d : ℝ} {ps : Array KLCurvePoint}
    (h : MartonPFR.DiagramLicenses τ d a ps) (hle : a≤b) : MartonPFR.DiagramLicenses τ d b ps where
  ensemble := h.ensemble
  cyclic := h.cyclic
  pair P Q := (h.pair P Q).trans (by linarith only [mul_le_mul_of_nonneg_right hle (ruzsaDistance_nonneg P Q)])

def pairTarget (den num j : Nat) : SparseRow := [(0,den),(j,-(num:ℤ))]
def curveTarget (den a b : Nat) : SparseRow := [(0,den),(1,-(a:ℤ)),(2,-(b:ℤ))]

theorem pair_consequence (r : SparseRow) (den num j : Nat) (cap : KLCap)
    (ok : sameRow r (pairTarget den num j)=true)
    (weights : 0<den ∧ 0<cap.den ∧ num*cap.den≤cap.num*den) {x : Nat → ℝ}
    (charge : 0≤x j) (result : sparseValue r x≤0) : x 0 ≤ cap.value*x j := by
  obtain ⟨hd,hc,hle⟩ := weights
  rw [sameRow_value ok] at result
  simp [pairTarget,sparseValue] at result
  have cmp : (num:ℝ) ≤ cap.value*den := by
    unfold KLCap.value
    rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hc)]
    exact_mod_cast hle
  have A := mul_le_mul_of_nonneg_right cmp charge
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hd : (0:ℝ)<den)).mp
  linarith only [result,A]

theorem curve_consequence (r : SparseRow) (den a b : Nat) (p : KLCurvePoint) (scale : KLCap)
    (ok : sameRow r (curveTarget den a b)=true)
    (weights : 0<den ∧ 0<p.den ∧ 0<scale.den ∧
      a*scale.den*p.den ≤ scale.num*p.a*den ∧ b*scale.den*p.den ≤ 2*scale.num*p.b*den)
    {x : Nat → ℝ} (hx : 0≤x 1) (hs : 0≤x 2) (result : sparseValue r x≤0) :
    x 0 ≤ scale.value * p.charge (x 1) (2*x 2) := by
  obtain ⟨hd,hp,hq,hl,hr⟩ := weights
  rw [sameRow_value ok] at result
  simp [curveTarget,sparseValue] at result
  have A : (a:ℝ) ≤ scale.value*(p.a/(p.den:ℝ))*den := by
    unfold KLCap.value
    rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hp))]
    have L : (a:ℝ)*scale.den*p.den≤scale.num*p.a*den := by exact_mod_cast hl
    linarith
  have B : (b:ℝ) ≤ 2*(scale.value*(p.b/(p.den:ℝ))*den) := by
    unfold KLCap.value
    rw [div_mul_div_comm,div_mul_eq_mul_div,mul_div_assoc',le_div_iff₀ (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hp))]
    have R : (b:ℝ)*scale.den*p.den≤2*scale.num*p.b*den := by exact_mod_cast hr
    linarith
  have L := mul_le_mul_of_nonneg_right A hx
  have R := mul_le_mul_of_nonneg_right B hs
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hd : (0:ℝ)<den)).mp
  unfold KLCurvePoint.charge
  linarith only [result,L,R]

end
end MartonPFR.Certificate
