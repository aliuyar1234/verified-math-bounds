import SpencerDiscrepancy.Heat
import SpencerDiscrepancy.LocalQuadratic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Second derivative along the parabolic path in the first descent. -/

namespace SpencerDiscrepancy.Heat

open Filter Topology Finset

noncomputable section

theorem path_deriv (P : List Term) {v y : ℝ → ℝ} {t v' y' : ℝ}
    (hv : HasDerivAt v v' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ eval P (v s) (y s))
      (eval (dt P) (v t) (y t)*v' + eval (dy P) (v t) (y t)*y') t := by
  induction P with
  | nil => simpa [eval,dt,dy] using hasDerivAt_const t (0:ℝ)
  | cons m ms ih =>
    have h := (((hv.pow m.timeDegree).const_mul m.coefficient).mul (hy.pow m.scoreDegree)).add ih
    convert h using 1
    · rfl
    · change (m.coefficient*m.timeDegree*(v t)^(m.timeDegree-1)*(y t)^m.scoreDegree +
        eval (dt ms) (v t) (y t))*v' +
        (m.coefficient*m.scoreDegree*(v t)^m.timeDegree*(y t)^(m.scoreDegree-1) +
        eval (dy ms) (v t) (y t))*y' = _
      simp only [Pi.pow_apply]
      ring

theorem path_smooth (P : List Term) {v y : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hy : ContDiff ℝ 2 y) :
    ContDiff ℝ 2 (fun t ↦ eval P (v t) (y t)) := by
  induction P with
  | nil => exact contDiff_const
  | cons m ms ih =>
    change ContDiff ℝ 2 (fun t ↦ m.coefficient*(v t)^m.timeDegree*(y t)^m.scoreDegree +
      eval ms (v t) (y t))
    fun_prop

def track (P : List Term) (v κ y u t : ℝ) := eval P (v-κ*t^2) (y+t*u)

theorem track_smooth (P : List Term) (v κ y u : ℝ) : ContDiff ℝ 2 (track P v κ y u) :=
  path_smooth P (by fun_prop) (by fun_prop)

theorem track_deriv (P : List Term) (v κ y u t : ℝ) :
    HasDerivAt (track P v κ y u) (track (dt P) v κ y u t*(-2*κ*t)+track (dy P) v κ y u t*u) t := by
  apply path_deriv
  · convert (((hasDerivAt_pow 2 t).const_mul κ).const_sub v) using 1 <;> simp <;> ring
  · convert ((hasDerivAt_id t).mul_const u).const_add y using 1 <;> simp

theorem track_second (P : List Term) (v κ y u : ℝ) :
    deriv (deriv (track P v κ y u)) 0 = -2*κ*eval (dt P) v y + eval (dy (dy P)) v y*u^2 := by
  have he : deriv (track P v κ y u) =
      fun t ↦ track (dt P) v κ y u t*(-2*κ*t)+track (dy P) v κ y u t*u :=
    funext fun t ↦ (track_deriv P v κ y u t).deriv
  rw [he]
  have h := ((track_deriv (dt P) v κ y u 0).mul ((hasDerivAt_id (0:ℝ)).const_mul (-2*κ))).add
    ((track_deriv (dy P) v κ y u 0).mul_const u)
  apply HasDerivAt.deriv
  apply h.congr_deriv
  simp [track]
  ring

theorem symmetric_sum {I : Type*} [Fintype I] (P : List Term) (v κ : ℝ) (y u : I → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hcurv : ∑ i, (-2*κ*eval (dt P) v (y i) + eval (dy (dy P)) v (y i)*(u i)^2) ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (∑ i, track P v κ (y i) (u i) t) + (∑ i, track P v κ (y i) (u i) (-t)) ≤
        2*(∑ i, eval P v (y i)) + ε*t^2 := by
  let f (t : ℝ) := ∑ i, track P v κ (y i) (u i) t
  have hC : ContDiff ℝ 2 f := by
    unfold f
    apply ContDiff.sum
    intro i _
    exact track_smooth _ _ _ _ _
  have he : deriv f = fun t ↦ ∑ i, deriv (track P v κ (y i) (u i)) t := by
    funext t
    apply HasDerivAt.deriv
    exact HasDerivAt.fun_sum fun i _ ↦ (track_smooth P v κ (y i) (u i)).differentiable (by norm_num) t |>.hasDerivAt
  have hd : deriv (deriv f) 0 ≤ 0 := by
    rw [he]
    have hh := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      (ContDiff.deriv' (n := 1) (track_smooth P v κ (y i) (u i))).differentiable (by norm_num) 0 |>.hasDerivAt
    rw [hh.deriv]
    simpa only [track_second] using hcurv
  have hh := upper_taylor isOpen_univ convex_univ (Set.mem_univ (0 : ℝ)) hC.contDiffOn
    (rfl : deriv f 0 = _) (rfl : deriv (deriv f) 0=_) (show 0 < ε/2 by linarith)
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [hh,hn.eventually hh] with t hp hm
  have hf0 : f 0 = ∑ i, eval P v (y i) := by simp [f,track]
  change f t + f (-t) ≤ _
  rw [hf0] at hp hm
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg t)]

end
end SpencerDiscrepancy.Heat
