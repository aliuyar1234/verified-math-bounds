import Dobrowolski.Spherical.Upstream.Jacobi

namespace Dobrowolski.Spherical

open SpherePacking Finset Real
open scoped RealInnerProductSpace

/-- Shift arbitrary nonnegative test weights to the last rows of the Jacobi
matrix. Their Rayleigh quotient bounds the top eigenvalue from below. -/
theorem weighted_window (n b w : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hzero : 0 < v 0)
    {a : ℝ} (hc : ∀ j < w, a ≤ Gegenbauer.jacobiCoefficient n 0 (b+j)) :
    2*a*(∑ j ∈ range w, v j*v (j+1)) / (∑ j ∈ range (w+1), v j^2) ≤
      Jacobi.topEigenvalue n 0 (b+w) := by
  let L := b+w
  let f (i : ℕ) := if i < b then 0 else v (i-b)
  let x : Jacobi.Space 0 L := WithLp.toLp 2 (fun i => f i.val)
  have he (j : ℕ) : f (b+j)=v j := by simp [f]
  have hx : x≠0 := by
    intro hh
    let i : Fin (L-0+1) := ⟨b,by dsimp [L]; omega⟩
    have H := congrArg (fun y : Jacobi.Space 0 L => y i) hh
    change f b=0 at H
    simp [f,hzero.ne'] at H
  have hn : ‖x‖^2 = ∑ j ∈ range (w+1), v j^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin (L-0+1), f i.val^2) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => f j^2),Nat.sub_zero]
    change (∑ i ∈ range (b+w+1), f i^2) = _
    rw [Nat.add_assoc,sum_range_add]
    have H : (∑ i ∈ range b, f i^2) = 0 := sum_eq_zero fun i hi => by simp [f,mem_range.mp hi]
    simp only [H,zero_add,he]
  have hip : inner ℝ (Jacobi.operator n 0 L x) x =
      2 * ∑ j ∈ range w, Gegenbauer.jacobiCoefficient n 0 (b+j)*v j*v (j+1) := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    let c (p : ℕ) := Gegenbauer.jacobiCoefficient n 0 (0+p)
    let ent (p q : ℕ) := (if p+1=q then c p else if q+1=p then c q else 0)*f q*f p
    change (∑ p : Fin (L-0+1), (∑ q : Fin (L-0+1),
      (if p.val+1=q.val then c p.val else if q.val+1=p.val then c q.val else 0)*f q.val)*f p.val) = _
    simp_rw [sum_mul]
    change (∑ p : Fin (L-0+1), ∑ q : Fin (L-0+1), ent p.val q.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun p => ∑ q : Fin (L-0+1), ent p q.val)]
    have hfin (p : ℕ) := Fin.sum_univ_eq_sum_range (ent p) (L-0+1)
    simp_rw [hfin]
    simp only [Nat.sub_zero]
    rw [SpectralAsymptotics.tridiagonal_quadratic_sum L c f]
    congr 1
    change (∑ i ∈ range (b+w), c i*f i*f (i+1))=_
    rw [sum_range_add]
    have hfirst : (∑ i ∈ range b, c i*f i*f (i+1)) = 0 :=
      sum_eq_zero fun i hi => by simp [f,mem_range.mp hi]
    rw [hfirst,zero_add]
    simp [he,Nat.add_assoc,c]
  have hpos : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have HR := Jacobi.rayleigh_le_top n 0 L x hx
  rw [Jacobi.rayleigh_eq_inner,hip,hn] at HR
  apply le_trans _ HR
  apply div_le_div_of_nonneg_right _ (hn ▸ hpos.le)
  rw [mul_assoc,mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have h := mul_le_mul_of_nonneg_right (hc j (mem_range.mp hj)) (mul_nonneg (hv j) (hv (j+1)))
  linarith only [h]

end Dobrowolski.Spherical
