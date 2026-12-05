import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AmbidextrousSofa

/-- Maximum of the prefix tangent vh-th²/2 over 0 ≤ h ≤ q, for v ≥ 0. -/
noncomputable def prefixLoss (q t v : ℝ) : ℝ :=
  (v^2 - (max 0 (v-q*t))^2) / (2*t)

theorem prefix_tangent_le {q t v h : ℝ} (ht : 0 < t) (hq : h ≤ q) :
    h*v-t*h^2/2 ≤ prefixLoss q t v := by
  unfold prefixLoss
  apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
  by_cases hcut : v ≤ q*t
  · rw [max_eq_left (by linarith : v-q*t ≤ 0)]
    nlinarith [sq_nonneg (v-t*h)]
  · rw [max_eq_right (by linarith : 0 ≤ v-q*t)]
    have h₁ := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (le_of_not_ge hcut))
    have h₂ := mul_nonneg ht.le (sq_nonneg (q-h))
    nlinarith [mul_nonneg ht.le h₁, mul_nonneg ht.le h₂]

theorem prefix_attained {q t v : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hv : 0 ≤ v) :
    ∃ h ∈ Set.Icc 0 q, prefixLoss q t v = h*v-t*h^2/2 := by
  by_cases hc : v ≤ q*t
  · refine ⟨v/t, ⟨div_nonneg hv ht.le, (div_le_iff₀ ht).mpr hc⟩, ?_⟩
    rw [prefixLoss, max_eq_left (by linarith : v-q*t ≤ 0)]
    field_simp
    ring
  · refine ⟨q, ⟨hq, le_rfl⟩, ?_⟩
    rw [prefixLoss, max_eq_right (by linarith : 0 ≤ v-q*t)]
    field_simp
    ring

theorem prefix_energy_le {q t v u : ℝ} (hq : 0 ≤ q) (ht : 0 < t)
    (hv : 0 ≤ v) (hu : 0 ≤ u) :
    prefixLoss q t v ≤ q*u + (v-u)^2/(2*t) := by
  obtain ⟨h, hh, he⟩ := prefix_attained hq ht hv
  rw [he, add_comm (q*u), ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 2*t)]
  nlinarith [sq_nonneg (v-u-t*h), mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hh.2) hu)]

theorem prefix_excess_identity (q t b c : ℝ) :
    prefixLoss q t b + prefixLoss q t c - (b-c)^2/(4*t) =
      (b+c)^2/(4*t) - ((max 0 (b-q*t))^2+(max 0 (c-q*t))^2)/(2*t) := by
  by_cases h : t = 0
  · simp [h, prefixLoss]
  · unfold prefixLoss
    field_simp
    ring

theorem prefix_bounds {q t v : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hv : 0 ≤ v) :
    0 ≤ prefixLoss q t v ∧ prefixLoss q t v ≤ q*v := by
  refine ⟨?_, ?_⟩
  · simpa using prefix_tangent_le (v := v) ht hq
  · obtain ⟨h, hh, he⟩ := prefix_attained hq ht hv
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hh.2 hv, mul_nonneg ht.le (sq_nonneg h)]

theorem excess_square_secant {l u x q : ℝ} (hx : l ≤ x) (hy : x ≤ u) (hlt : l < u) :
    (max 0 (x-q))^2 ≤
      ((u-x)*(max 0 (l-q))^2 + (x-l)*(max 0 (u-q))^2)/(u-l) := by
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  by_cases h : x ≤ q
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · rw [max_eq_right (by linarith : 0 ≤ x-q), max_eq_right (by linarith : 0 ≤ u-q)]
    by_cases h₁ : l ≤ q
    · rw [max_eq_left (sub_nonpos.mpr h₁)]
      have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_of_not_ge h))
      have h₃ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h₁)
      have h₄ := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr h₁)
      nlinarith [mul_nonneg h₂ (sub_nonneg.mpr (le_of_not_ge h)),
        mul_nonneg h₂ (sub_nonneg.mpr hy), mul_nonneg h₃ (sub_nonneg.mpr hy),
        mul_nonneg h₄ (sub_nonneg.mpr hy)]
    · rw [max_eq_right (by linarith : 0 ≤ l-q)]
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
        (sub_nonneg.mpr hlt.le)]

theorem area_tangent {T z loss : ℝ} (ht : 0 ≤ T) (h : T*z^2 + loss ≤ z) (v : ℝ) :
    (2*T*v-1)*z + loss ≤ T*v^2 := by
  nlinarith [mul_nonneg ht (sq_nonneg (z-v))]

theorem auxiliary_square (k z e : ℝ) (hk : k ≠ 0) :
    2*z*e+k*z^2 = ((e+k*z)^2-e^2)/k := by
  field_simp
  ring

theorem square_tangent (a x : ℝ) : 2*a*x-a^2 ≤ x^2 := by
  nlinarith [sq_nonneg (x-a)]

theorem square_secant {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    x^2 ≤ (l+u)*x-l*u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem product_upper_left {z e zl eu : ℝ} (hl : zl ≤ z) (hu : e ≤ eu) :
    z*e ≤ zl*e + eu*z-zl*eu := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem product_upper_right {z e zu el : ℝ} (hu : z ≤ zu) (hl : el ≤ e) :
    z*e ≤ zu*e + el*z-zu*el := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

end AmbidextrousSofa
