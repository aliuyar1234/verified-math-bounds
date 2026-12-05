import AmbidextrousSofa.LossBounds

namespace AmbidextrousSofa

noncomputable def V (K z ell : ℝ) : ℝ := 2*z*ell+K*z^2
noncomputable def J (t B C : ℝ) : ℝ :=
  1+prefixLoss (1/4) t B+prefixLoss (1/4) t C-(B-C)^2/(4*t)

theorem V_square {K : ℝ} (hK : 0 < K) (z ell : ℝ) :
    V K z ell = ((ell+K*z)^2-ell^2)/K := auxiliary_square K z ell hK.ne'

theorem V_upper {K z ell : ℝ} (hK : 0 ≤ K) (hz : z ∈ Set.Icc (0:ℝ) (61/100))
    (hell : ell ∈ Set.Icc (0:ℝ) (2*z)) (constant : (4+K)*(61/100)^2 < 20) :
    V K z ell ∈ Set.Icc (0:ℝ) 20 := by
  have he := mul_le_mul_of_nonneg_left hell.2 hz.1
  have hh : z^2 ≤ (61/100:ℝ)^2 := by nlinarith [sq_le_sq' (by linarith [hz.1] : -(61/100:ℝ) ≤ z) hz.2]
  unfold V
  exact ⟨by nlinarith [mul_nonneg hz.1 hell.1,mul_nonneg hK (sq_nonneg z)],
    by nlinarith only [he,hh,mul_le_mul_of_nonneg_left hh hK,constant]⟩

theorem J_bounds {t B C z : ℝ} (ht : 0 < t) (hB : B ∈ Set.Icc 0 z)
    (hC : C ∈ Set.Icc 0 z) (hz : z ≤ 61/100) (hsmall : (61/100:ℝ)^2 < 4*t) :
    J t B C ∈ Set.Icc (0:ℝ) 2 := by
  have h₁ := prefix_bounds (q:=1/4) (by norm_num) ht hB.1
  have h₂ := prefix_bounds (q:=1/4) (by norm_num) ht hC.1
  have hδ : (B-C)^2 ≤ (61/100:ℝ)^2 := sq_le_sq' (by linarith [hB.1,hC.2]) (by linarith [hB.2,hC.1])
  have hd : (B-C)^2/(4*t) ≤ 1 := (div_le_one (by positivity)).mpr (hδ.trans hsmall.le)
  have hnon := div_nonneg (sq_nonneg (B-C)) (by positivity : 0 ≤ 4*t)
  unfold J
  exact ⟨by linarith [h₁.1,h₂.1], by linarith [h₁.2,h₂.2,hB.2,hC.2]⟩

theorem ordered_area_row {T N z ell t B C tangent outside loss : ℝ}
    (area : 2*(loss+outside) ≤ z-T*z^2)
    (plane : tangent-z*ell-N*z^2/2 + prefixLoss (1/4) t B + prefixLoss (1/4) t C
      -(B-C)^2/(4*t) ≤ loss) :
    2*tangent+2*outside+2*J t B C-2-z ≤ V (N-T) z ell := by
  unfold J V
  linarith only [area,plane]

theorem V_secant_H {K z ell l u : ℝ} (hk : 0 < K)
    (hH : ell+K*z ∈ Set.Icc l u) (v : ℝ) :
    V K z ell ≤ ((l+u)*(ell+K*z)-l*u-2*v*ell+v^2)/K := by
  rw [V_square hk]
  apply div_le_div_of_nonneg_right _ hk.le
  linarith [square_secant hH.1 hH.2,square_tangent v ell]

theorem V_secant_left {K z ell zl zu eu : ℝ} (hk : 0 ≤ K)
    (hz : z ∈ Set.Icc zl zu) (he : ell ≤ eu) :
    V K z ell ≤ 2*zl*ell+2*eu*z-2*zl*eu+K*((zl+zu)*z-zl*zu) := by
  unfold V
  linarith only [product_upper_left hz.1 he,mul_le_mul_of_nonneg_left (square_secant hz.1 hz.2) hk]

theorem V_secant_right {K z ell zl zu el : ℝ} (hk : 0 ≤ K)
    (hz : z ∈ Set.Icc zl zu) (he : el ≤ ell) :
    V K z ell ≤ 2*zu*ell+2*el*z-2*zu*el+K*((zl+zu)*z-zl*zu) := by
  unfold V
  linarith only [product_upper_right hz.2 he,mul_le_mul_of_nonneg_left (square_secant hz.1 hz.2) hk]

end AmbidextrousSofa
