import Dobrowolski.Spherical.Upstream.Features
import Dobrowolski.PackingVolume

namespace Dobrowolski.Spherical

open Module Finset Real MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

/-- Adding the vertical coordinate and dividing by the radius embeds any
finite separated subset of a ball as a unit spherical code of the same size. -/
theorem code_of_ball {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : Finset ι) (v : ι → E) {R D s : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hrad : 2*R^2*(1-s)=D^2)
    (hin : ∀ i ∈ t, ‖v i‖ ≤ R)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i≠j → D ≤ ‖v i-v j‖) :
    ∃ C : SpherePacking.SphericalCode (finrank ℝ E+1) s, C.points.card=t.card := by
  classical
  let B := WithLp 2 (E × ℝ)
  have dim : finrank ℝ B = finrank ℝ E+1 :=
    ((WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq).trans (by simp [Module.finrank_prod])
  let e := ((stdOrthonormalBasis ℝ B).reindex (finCongr dim)).repr
  let u (i : ι) : B := WithLp.toLp 2 (v i,sqrt (R^2-‖v i‖^2))
  let p (i : ι) := R⁻¹ • e (u i)
  have ip (i j : ι) : inner ℝ (u i) (u j) =
      inner ℝ (v i) (v j)+sqrt (R^2-‖v i‖^2)*sqrt (R^2-‖v j‖^2) := by
    change inner ℝ (v i) (v j) + inner ℝ (sqrt (R^2-‖v i‖^2)) (sqrt (R^2-‖v j‖^2)) = _
    rw [Real.inner_apply]
  have hin' (i : ι) (hi : i ∈ t) := pow_le_pow_left₀ (norm_nonneg _) (hin i hi) 2
  have hu (i : ι) (hi : i ∈ t) : ‖u i‖ = R := by
    have hh := ip i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← sq,
      sq_sqrt (sub_nonneg.mpr (hin' i hi))] at hh
    nlinarith only [hh,norm_nonneg (u i),hR]
  have inj : Set.InjOn p t := by
    intro i hi j hj hij
    by_contra hn
    have hh : u i = u j := e.injective ((smul_right_injective _ (inv_ne_zero hR.ne')) hij)
    have hv : v i = v j := congrArg (fun q : B => q.fst) hh
    have h := hsep i hi j hj hn
    rw [hv,sub_self,norm_zero] at h
    linarith
  refine ⟨⟨t.image p,?_,?_⟩,card_image_of_injOn inj⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp [p,norm_smul,abs_of_pos hR,hu i hi,hR.ne']
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hh := sphere_lift_inner_bound (hin' i hi) (hin' j hj) hD.le
      (hsep i hi j hj (fun h => hxy (congrArg p h))) hrad
    change inner ℝ (R⁻¹ • e (u i)) (R⁻¹ • e (u j)) ≤ s
    rw [real_inner_smul_left,real_inner_smul_right,e.inner_map_map,ip]
    field_simp [hR]
    nlinarith only [hh]

/-- Passing from a spherical-code bound to a lattice covolume costs one
factor for the coloring and one for the maximum code size. -/
theorem ball_volume_of_codes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (G : AddSubgroup E) [Countable G] {μ : Measure E} [VAddInvariantMeasure G E μ] {F : Set E}
    (hF : IsAddFundamentalDomain G F μ) (e : Finset G) (hs : ∀ a ∈ e, -a ∈ e)
    {D R s : ℝ} (A : ℕ) (hD : 0 < D) (hR : 0 < R) (hrad : 2*R^2*(1-s)=D^2)
    (hsep : ∀ g : G, g ≠ 0 → g ∉ e → D ≤ ‖(g:E)‖)
    (hc : ∀ C : SpherePacking.SphericalCode (finrank ℝ E+1) s, C.points.card ≤ A) :
    μ (closedBall (0:E) R) ≤ ((e.card+1)*A:ℕ)*μ F := by
  apply ball_lattice_volume G hF e hs A hsep
  intro x t hin hdist
  obtain ⟨C,hcard⟩ := code_of_ball t (fun g : G => (g:E)+x) hR hD hrad hin
    (by simpa only [add_sub_add_right_eq_sub] using hdist)
  exact hcard ▸ hc C

end Dobrowolski.Spherical
