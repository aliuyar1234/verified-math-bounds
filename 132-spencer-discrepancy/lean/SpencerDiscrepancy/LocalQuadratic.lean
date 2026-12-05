import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-! Local quadratic control from two derivatives. -/

namespace SpencerDiscrepancy

open Set Filter Topology

theorem upper_taylor {f : ℝ → ℝ} {D : Set ℝ} {z slope curv ε : ℝ}
    (ho : IsOpen D) (hc : Convex ℝ D) (hz : z ∈ D)
    (hf : ContDiffOn ℝ 2 f D) (h₁ : deriv f z = slope) (h₂ : deriv (deriv f) z = curv)
    (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, f y ≤ f z + slope*(y-z) + (curv/2+ε)*(y-z)^2 := by
  have H := (taylor_isLittleO hc hz hf).bound hε
  rw [nhdsWithin_eq_nhds.2 (ho.mem_nhds hz)] at H
  have he (y : ℝ) : taylorWithinEval f 2 D z y =
      f z + slope*(y-z) + curv*(y-z)^2/2 := by
    rw [taylor_within_apply]
    have hu : UniqueDiffOn ℝ D := ho.uniqueDiffOn
    have hc' : ContDiffAt ℝ 2 f z := (hf z hz).contDiffAt (ho.mem_nhds hz)
    have h₁' : iteratedDerivWithin 1 f D z = slope := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hc'.of_le (by norm_num)) hz]
      simpa using h₁
    have h₂' : iteratedDerivWithin 2 f D z = curv := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hc' hz]
      simpa [iteratedDeriv_succ] using h₂
    norm_num [Finset.sum_range_succ,h₁',h₂',Nat.factorial,smul_eq_mul]
    ring
  filter_upwards [H] with y hy
  simp only [Real.norm_eq_abs,he,abs_of_nonneg (sq_nonneg (y-z))] at hy
  linarith [(le_abs_self (f y - (f z + slope*(y-z) + curv*(y-z)^2/2))).trans hy]

def StrongSupport (f : ℝ → ℝ) (z slope w : ℝ) : Prop :=
  ∀ W : ℝ, w < W → ∀ᶠ y in 𝓝 z, f y ≤ f z + slope*(y-z) - (y-z)^2/(2*W)

theorem strongSupport_of_taylor {f : ℝ → ℝ} {D : Set ℝ} {z slope w : ℝ}
    (ho : IsOpen D) (hc : Convex ℝ D) (hz : z ∈ D)
    (hf : ContDiffOn ℝ 2 f D) (h₁ : deriv f z = slope) (h₂ : deriv (deriv f) z = -1/w)
    (hw : 0 < w) : StrongSupport f z slope w := by
  intro W hW
  have hW' := hw.trans hW
  have hε : 0 < 1/(2*w)-1/(2*W) := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  filter_upwards [upper_taylor ho hc hz hf h₁ h₂ hε] with y hy
  apply hy.trans
  apply le_of_eq
  ring

theorem StrongSupport.mono {f : ℝ → ℝ} {z s w W : ℝ} (h : StrongSupport f z s w)
    (hw : w ≤ W) : StrongSupport f z s W := fun _ h' ↦ h _ (hw.trans_lt h')

theorem StrongSupport.congr {f g : ℝ → ℝ} {z s w : ℝ}
    (h : StrongSupport f z s w) (he : g =ᶠ[𝓝 z] f) : StrongSupport g z s w := by
  intro W hW
  filter_upwards [he,h W hW] with y hy hy'
  simpa only [hy,he.self_of_nhds] using hy'

theorem StrongSupport.glue {f g : ℝ → ℝ} {z s w₁ w₂ : ℝ}
    (hf : StrongSupport f z s w₁) (hg : StrongSupport g z s w₂) (he : f z = g z) :
    StrongSupport (fun y ↦ if y ≤ z then f y else g y) z s (max w₁ w₂) := by
  intro W hW
  filter_upwards [hf W ((le_max_left _ _).trans_lt hW),hg W ((le_max_right _ _).trans_lt hW)] with y h₁ h₂
  rw [ite_eq_left le_rfl]
  split <;> first | exact h₁ | rwa [he]

end SpencerDiscrepancy
