import Grothendieck.CircleCertificates

open MeasureTheory Metric Set
open scoped Topology

namespace Grothendieck.Covariance

noncomputable def signedCov (p : ℝ) (neg : Bool) (z : ℂ) := if neg then -cov p z else cov p z

noncomputable def continuation (F : ℂ × ℂ → ℂ) (p q : ℝ) (neg : Bool) (z : ℂ) :=
  densityKernel F (cov p z) (signedCov q neg z)

private theorem odd_tail {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1)
    {r R M L p q : ℝ} (neg : Bool) (hr : 1<r) (hR : r<R) (hL : 0≤L) (hL' : L<1) (hM : 0≤M)
    (pa : ∀ s∈Icc (0:ℝ) 1, 0≤L^2-realSquare p R s)
    (qa : ∀ s∈Icc (0:ℝ) 1, 0≤L^2-realSquare q R s)
    (hm : ∀ s∈Icc (0:ℝ) 1, 0≤massTest p q r M s) (N : ℕ) :
    Summable (fun k : ℕ => ‖taylorCoefficient (continuation F p q neg) (2*(k+N)+1)‖) ∧
    ∑' k : ℕ, ‖taylorCoefficient (continuation F p q neg) (2*(k+N)+1)‖ ≤
      Real.sqrt (M^2*((r⁻¹^(2*N+1))^2/(1-(r⁻¹)^2))) := by
  have hr0 : 0<r := by linarith
  have hR0 : 0<R := by linarith
  have ps {z} (hz : z∈closedBall (0:ℂ) R) := strip hR0 hL hL' pa hz
  have qs {z} (hz : z∈closedBall (0:ℂ) R) := strip hR0 hL hL' qa hz
  have qq {z} (hz : z∈closedBall (0:ℂ) R) : |(signedCov q neg z).re|<1 := by
    cases neg <;> simpa [signedCov] using qs hz
  have hd : Differentiable ℂ (signedCov q neg) := by cases neg <;> unfold signedCov cov <;> simp <;> fun_prop
  have hf : DifferentiableOn ℂ (continuation F p q neg) (ball 0 R) :=
    (densityKernel_analytic hF hn (show Differentiable ℂ (cov p) by unfold cov; fun_prop) hd).differentiableOn.mono
      fun _ hz => ⟨ps (ball_subset_closedBall hz),qq (ball_subset_closedBall hz)⟩
  have hb (z) (hz : z∈sphere (0:ℂ) r) : ‖continuation F p q neg z‖ ≤ M := by
    have hz' : z∈closedBall 0 R := closedBall_subset_closedBall hR.le (sphere_subset_closedBall hz)
    have h := densityKernel_norm_le hn (ps hz') (qq hz')
    have hc := circle_mass hr0 hM hm hz (ps hz') (qs hz')
    apply h.trans
    cases neg <;> simpa [signedCov] using hc
  obtain ⟨hs,ht⟩ := analytic_hardy_tail hr hR hf hb (2*N+1)
  have he := tsum_comp_le_tsum_of_inj hs (fun k => norm_nonneg _)
      (i := fun k : ℕ => 2*k) (fun a b h => by change 2*a=2*b at h; omega)
  have hh := hs.comp_injective (i := fun k : ℕ => 2*k) (fun a b h => by change 2*a=2*b at h; omega)
  constructor
  · simpa only [Function.comp_def,Nat.mul_add,Nat.add_assoc] using hh
  · simpa only [Function.comp_def,Nat.mul_add,Nat.add_assoc] using he.trans ht

theorem strong_tail {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) :
    ∑' k : ℕ, ‖taylorCoefficient (continuation F (114/125) (3/250) false) (2*(k+610)+1)‖ ≤
      856/100000000 := by
  refine (odd_tail hF hn false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) strongStrip0 strongStrip1 strongMass 610).2.trans ?_
  apply (Real.sqrt_le_left (by norm_num)).mpr
  have hq : (115:ℚ)^2*((((203/200:ℚ)⁻¹)^(2*610+1))^2/(1-((203/200:ℚ)⁻¹)^2)) ≤
      (856/100000000:ℚ)^2 := by decide +kernel
  have hh := (Rat.cast_le (K:=ℝ)).2 hq
  push_cast at hh
  simpa only [one_div] using hh

theorem mild_tail {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) :
    ∑' k : ℕ, ‖taylorCoefficient (continuation F (3/40) (1/40) true) (2*(k+173)+1)‖ ≤
      86/100000000 := by
  refine (odd_tail hF hn true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) mildStrip0 mildStrip1 mildMass 173).2.trans ?_
  apply (Real.sqrt_le_left (by norm_num)).mpr
  have hq : (32:ℚ)^2*((((211/200:ℚ)⁻¹)^(2*173+1))^2/(1-((211/200:ℚ)⁻¹)^2)) ≤
      (86/100000000:ℚ)^2 := by decide +kernel
  have hh := (Rat.cast_le (K:=ℝ)).2 hq
  push_cast at hh
  simpa only [one_div] using hh

theorem strong_summable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) :
    Summable (fun k : ℕ => ‖taylorCoefficient (continuation F (114/125) (3/250) false) (2*(k+610)+1)‖) :=
  (odd_tail hF hn false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) strongStrip0 strongStrip1 strongMass 610).1

theorem mild_summable {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1) :
    Summable (fun k : ℕ => ‖taylorCoefficient (continuation F (3/40) (1/40) true) (2*(k+173)+1)‖) :=
  (odd_tail hF hn true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) mildStrip0 mildStrip1 mildMass 173).1

end Grothendieck.Covariance
