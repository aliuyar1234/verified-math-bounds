import Grothendieck.GaussianModes
import Grothendieck.KernelAnalytic
import Grothendieck.RealLaw

open MeasureTheory Complex Filter
open scoped Topology Real ComplexConjugate

namespace Grothendieck

theorem diagonalDensity_eq_mehler (t : ℂ) (ht : 1-t^2 ≠ 0) (p : GaussianDiagonal) :
    diagonalDensity t p = diagonalDensity 0 p *
      mehler t (combineDiagonal p 0) (combineDiagonal p 1) := by
  obtain ⟨hl,hr⟩ := combineDiagonal_quadratics p
  let A : ℂ := planarSq p.1
  let B : ℂ := planarSq p.2
  have hn : (1+t)*(1-t) ≠ 0 := by rwa [show (1+t)*(1-t)=1-t^2 by ring]
  have h₁ := (mul_ne_zero_iff.mp hn).1
  have h₂ := (mul_ne_zero_iff.mp hn).2
  have alg : -(1+t)⁻¹*A-(1-t)⁻¹*B = -A-B+(t*(A-B)-t^2*(A+B))/(1-t^2) := by
    field_simp [h₁,h₂,ht]; ring
  simp only [diagonalDensity_exp,mehler,hr,hl,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,
    add_zero,inv_one,neg_one_mul,mul_inv_rev]
  change ((1-t^2)⁻¹*((π:ℂ)^2)⁻¹)*Complex.exp (-(1+t)⁻¹*A-(1-t)⁻¹*B) = _
  rw [alg,Complex.exp_add]
  dsimp [A,B]
  ac_rfl

theorem diagonalDensity_wick_coefficient (p : GaussianDiagonal) (n : ℕ) :
    taylorCoefficient (fun t => diagonalDensity t p) n = diagonalDensity 0 p *
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ)/n.factorial *
        (wickPolynomial (combineDiagonal p 1) (n-i) i * wickPolynomial (combineDiagonal p 0) i (n-i)) := by
  have he : (fun t => diagonalDensity t p) =ᶠ[𝓝 0] fun t =>
      diagonalDensity 0 p * mehler t (combineDiagonal p 0) (combineDiagonal p 1) := by
    have hc : ContinuousAt (fun t : ℂ => 1-t^2) 0 := by fun_prop
    filter_upwards [hc.eventually_ne (show 1-(0:ℂ)^2 ≠ 0 by norm_num)] with t ht
    exact diagonalDensity_eq_mehler t ht p
  rw [← mehler_wick_coefficient]
  unfold taylorCoefficient
  rw [he.iteratedDeriv_eq n,iteratedDeriv_const_mul_field]
  ring

end Grothendieck
