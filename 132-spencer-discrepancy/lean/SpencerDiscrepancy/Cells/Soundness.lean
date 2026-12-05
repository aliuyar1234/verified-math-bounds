import SpencerDiscrepancy.Cells.Checker
import Mathlib.Tactic

/-! Interpretation of the integer tests as inequalities on real intervals. -/

namespace SpencerDiscrepancy.Cells

theorem quadratic_on_interval {a l c B V y : ℝ} (ha : 0 < a) (hy : B ≤ y) (hy' : y ≤ V)
    (test : (0 ≤ 2*a*B+l ∧ 0 ≤ a*B^2+l*B+c) ∨
      (2*a*V+l ≤ 0 ∧ 0 ≤ a*V^2+l*V+c) ∨ l^2 ≤ 4*a*c) :
    0 ≤ a*y^2+l*y+c := by
  rcases test with ⟨hd,hv⟩ | ⟨hd,hv⟩ | hdisc
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr hy), mul_nonneg ha.le (sq_nonneg (y-B))]
  · nlinarith [mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr hy'),
      mul_nonneg ha.le (sq_nonneg (y-V))]
  · apply nonneg_of_mul_nonneg_right (a := 4*a) _ (by positivity)
    nlinarith [sq_nonneg (2*a*y+l)]

structure EndpointBounds (B V Z z b w : ℝ) : Prop where
  budget : w ≤ B
  charge : w ≤ b
  cap : w ≤ V*z
  mixed : ∀ ρ : ℝ, B ≤ ρ → ρ ≤ V →
    0 ≤ z*ρ^2 + ((Z-1)*b - B*z - Z*w)*ρ + B*w

/-- Convert the integer, cleared-denominator endpoint test to its real meaning. -/
theorem endpoint_sound (p : Parameters) (k : Knot) (g : Int) (hs : 0 < p.scale)
    (hg : 0 < g) (h : endpoint p k g = true) :
    let S : ℝ := p.scale
    let x : ℝ := k.x
    let F : ℝ := k.value
    let P : ℝ := k.slope
    EndpointBounds (p.budget / S) (p.cap / S) (p.tailStart / S)
      (x/S) ((2*x*P-F*S)/S^2) (S/g) := by
  dsimp only
  let s := p.scale
  let b := 2*k.x*k.slope-k.value*s
  let a := k.x*s*g
  let l := (p.tailStart-s)*b*g-p.budget*k.x*s*g-p.tailStart*s^3
  let c := p.budget*s^4
  simp only [endpoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc, or_assoc] at h
  obtain ⟨hx, _, hB, hb, hV, hq⟩ := h
  have hs' : (0 : ℝ) < p.scale := by exact_mod_cast hs
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hx' : (0 : ℝ) < k.x := by exact_mod_cast hx
  have hB' : (p.scale : ℝ)^2 ≤ p.budget * (g : ℝ) := by exact_mod_cast hB
  have hb' : (p.scale : ℝ)^3 ≤ (2*(k.x : ℝ)*k.slope-k.value*p.scale)*g := by exact_mod_cast hb
  have hV' : (p.scale : ℝ)^3 ≤ (p.cap : ℝ)*k.x*g := by exact_mod_cast hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith
  · intro ρ hlow hhigh
    let y := ρ*(p.scale : ℝ)
    have hlow' : (p.budget : ℝ) ≤ y := (div_le_iff₀ hs').mp hlow
    have hhigh' : y ≤ (p.cap : ℝ) := (le_div_iff₀ hs').mp hhigh
    have hqa : (0 : ℝ) < a := by dsimp [a,s]; positivity
    have hq' : (0 ≤ 2*(a : ℝ)*p.budget+l ∧ 0 ≤ a*(p.budget : ℝ)^2+l*(p.budget : ℝ)+c) ∨
        (2*(a : ℝ)*p.cap+l ≤ 0 ∧ 0 ≤ a*(p.cap : ℝ)^2+l*(p.cap : ℝ)+c) ∨
        (l : ℝ)^2 ≤ 4*a*c := by
      change (0 ≤ 2*a*p.budget+l ∧ 0 ≤ a*p.budget^2+l*p.budget+c) ∨
        (2*a*p.cap+l ≤ 0 ∧ 0 ≤ a*p.cap^2+l*p.cap+c) ∨ l^2 ≤ 4*a*c at hq
      exact_mod_cast hq
    have hreal := quadratic_on_interval hqa hlow' hhigh' hq'
    dsimp [a,b,l,c,s,y] at hreal
    push_cast at hreal
    apply nonneg_of_mul_nonneg_right (a := (p.scale : ℝ)^4*g) _ (by positivity)
    convert hreal using 1
    field_simp

/-- Interpolation between endpoint bounds for a quadratic profile.
The charge exceeds its chord by precisely 3*g*t*(h-t)/2. -/
theorem cell_interpolate {B V Z z b₀ p g h w : ℝ}
    (hZ : 1 ≤ Z) (hB : 0 ≤ B) (hpos : 0 < h) (hg : 0 ≤ g)
    (h₀ : EndpointBounds B V Z z b₀ w)
    (h₁ : EndpointBounds B V Z (z+h) (b₀+(p-2*z*g)*h-3*g*h^2/2) w)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ h) :
    EndpointBounds B V Z (z+t) (b₀+(p-2*z*g)*t-3*g*t^2/2) w := by
  let α := t/h
  have hα : 0 ≤ α := div_nonneg ht hpos.le
  have hβ : 0 ≤ 1-α := sub_nonneg.mpr ((div_le_one hpos).mpr ht')
  have hαt : α*h=t := div_mul_cancel₀ _ hpos.ne'
  let b₁ := b₀+(p-2*z*g)*h-3*g*h^2/2
  let bt := b₀+(p-2*z*g)*t-3*g*t^2/2
  have hb : (1-α)*b₀ + α*b₁ ≤ bt := by
    have he : bt - ((1-α)*b₀+α*b₁) = 3*g*t*(h-t)/2 := by
      dsimp [bt,b₁]
      linear_combination (p-2*z*g-3*g*h/2)*(-hαt)
    linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3*g) ht) (sub_nonneg.mpr ht')]
  have hz : (1-α)*z + α*(z+h) = z+t := by linarith
  refine ⟨h₀.budget, ?_, ?_, ?_⟩
  · change w ≤ bt
    have h₁b : w ≤ b₁ := h₁.charge
    linarith only [mul_le_mul_of_nonneg_left h₀.charge hβ, mul_le_mul_of_nonneg_left h₁b hα, hb]
  · have hcap := add_le_add (mul_le_mul_of_nonneg_left h₀.cap hβ)
        (mul_le_mul_of_nonneg_left h₁.cap hα)
    linear_combination hcap + V*hz
  · intro ρ hl hr
    have h₀' := h₀.mixed ρ hl hr
    have h₁' := h₁.mixed ρ hl hr
    change 0 ≤ (z+t)*ρ^2 + ((Z-1)*bt-B*(z+t)-Z*w)*ρ+B*w
    have hcharge := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (sub_nonneg.mpr hZ) (hB.trans hl))
    linear_combination (1-α)*h₀' + α*h₁' + hcharge + (ρ^2-B*ρ)*hz

/-- The actual quadratic starting at a certified knot, interpreted in real units. -/
noncomputable def chargeAt (p : Parameters) (k : Knot) (g : Int) (t : ℝ) : ℝ :=
  let s : ℝ := p.scale
  let z := k.x / s
  let slope := k.slope / s
  let curv := g / s
  2*(z+t)*(slope-curv*t) - (k.value/s+slope*t-curv*t^2/2)

/-- Every accepted step satisfies all the threshold inequalities at every real point in it. -/
theorem step_sound (p : Parameters) (k : Knot) (step : Step)
    (hs : 0 < p.scale) (hB : 0 ≤ p.budget) (hZ : p.scale ≤ p.tailStart)
    (hok : stepOK p k step = true) {t : ℝ} (ht : 0 ≤ t)
    (hstop : t ≤ (step.stop.x-k.x : ℝ)/p.scale) :
    let s : ℝ := p.scale
    EndpointBounds (p.budget/s) (p.cap/s) (p.tailStart/s)
      (k.x/s+t) (chargeAt p k step.curvature t) (s/step.curvature) := by
  dsimp only
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hl, hg, hp, hf, h₀, h₁⟩ := hok
  have hs' : (0 : ℝ) < p.scale := by exact_mod_cast hs
  have hg' : (0 : ℝ) < step.curvature := by exact_mod_cast hg
  have hl' : (0 : ℝ) < step.stop.x-k.x := by exact_mod_cast hl
  have hp' : ((step.stop.slope : ℝ)-k.slope)*p.scale =
      -(step.curvature : ℝ)*(step.stop.x-k.x) := by exact_mod_cast hp
  have hf' : ((step.stop.value : ℝ)-k.value)*2*p.scale^2 =
      2*(k.slope : ℝ)*(step.stop.x-k.x)*p.scale - step.curvature*(step.stop.x-k.x : ℝ)^2 := by
    exact_mod_cast hf
  let S : ℝ := p.scale
  let z := k.x/S
  let b := (2*(k.x : ℝ)*k.slope-k.value*p.scale)/S^2
  let h := (step.stop.x-k.x : ℝ)/S
  let P := k.slope/S
  let G := step.curvature/S
  have hz : z+h = step.stop.x/S := by dsimp [z,h]; ring
  have hcharge : b+(P-2*z*G)*h-3*G*h^2/2 =
      (2*(step.stop.x : ℝ)*step.stop.slope-step.stop.value*p.scale)/S^2 := by
    dsimp [b,P,z,G,h,S]
    field_simp
    linear_combination -4*(step.stop.x : ℝ)*hp' + hf'
  have h₁' := endpoint_sound p step.stop step.curvature hs hg h₁
  have hsZ : 1 ≤ (p.tailStart : ℝ)/S := (one_le_div (by exact hs')).mpr (by dsimp [S]; exact_mod_cast hZ)
  have he := cell_interpolate (z := z) (b₀ := b) (p := P) (g := G) (h := h)
    hsZ (div_nonneg (by exact_mod_cast hB) hs'.le) (div_pos hl' hs')
    (div_nonneg hg'.le hs'.le) (endpoint_sound p k step.curvature hs hg h₀)
    (by rw [hz, hcharge]; exact h₁') ht hstop
  convert he using 1
  dsimp [chargeAt,b,P,z,G,S]
  field_simp
  ring

end SpencerDiscrepancy.Cells
