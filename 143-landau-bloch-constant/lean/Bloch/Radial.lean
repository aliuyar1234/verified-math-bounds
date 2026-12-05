import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.Homotopy.Lifting

open Set Metric Filter Topology
open scoped unitInterval

namespace Bloch

/-- Each segment from the base value has a continuous lift in the open unit disk.
The lifts for distinct endpoints are chosen independently. -/
def HasRadialLift (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ball (0 : ℂ) 1),
    (γ 0 : ℂ) = 0 ∧ ∀ t, f (γ t) = f 0 + (t : ℝ) • (z - f 0)

private theorem localHomeomorph_disk {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) :
    IsLocalHomeomorph ((ball (0 : ℂ) 1).domRestrict f) := by
  have H : IsLocalHomeomorphOn f (ball (0 : ℂ) 1) := by
    intro x hx
    have d := (hd.analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
    have e := d.hasStrictFDerivAt_equiv (hn x hx)
    exact ⟨e.toOpenPartialHomeomorph f, e.mem_toOpenPartialHomeomorph_source, rfl⟩
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact H.comp (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
    (fun x _ => x.property)

/-- A family of separate continuous radial lifts yields one holomorphic inverse on
the entire target disk. The base value may lie outside that disk. -/
theorem inverseBranch_of_radialLifts {f : ℂ → ℂ} {w : ℂ} {C : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hl : ∀ z ∈ ball w C, HasRadialLift f z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball w C) ∧
      MapsTo g (ball w C) (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball w C, f (g z) = z := by
  classical
  choose γ hzero hlift using fun z : ball w C => hl z z.property
  let p := (ball (0 : ℂ) 1).domRestrict f
  let F : C(unitInterval × ball w C, ℂ) := ⟨fun q =>
    f 0 + (q.1 : ℝ) • ((q.2 : ℂ) - f 0), by fun_prop⟩
  let G (q : unitInterval × ball w C) := γ q.2 q.1
  have Gcont : Continuous G := by
    apply (localHomeomorph_disk hd hn).continuous_lift (T2Space.isSeparatedMap p) F
    · funext q
      exact hlift q.2 q.1
    · have h : (fun a : ball w C => G (0, a)) =
          fun _ => (⟨0, mem_ball_self zero_lt_one⟩ : ball (0 : ℂ) 1) :=
        funext fun a => Subtype.ext (hzero a)
      rw [h]
      exact continuous_const
    · exact fun a => (γ a).continuous
  let g (z : ℂ) : ℂ := if h : z ∈ ball w C then G (1, ⟨z, h⟩) else 0
  have hval (z : ℂ) (hz : z ∈ ball w C) : g z = (G (1, ⟨z, hz⟩) : ℂ) := by exact dite_eq_left hz
  have hg : ContinuousOn g (ball w C) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (ball w C).domRestrict g = fun z => (G (1, z) : ℂ) :=
      funext fun z => hval z z.property
    rw [eq]
    exact continuous_subtype_val.comp (Gcont.comp (continuous_const.prodMk continuous_id))
  have hm : MapsTo g (ball w C) (ball (0 : ℂ) 1) := fun z hz =>
    (hval z hz) ▸ (G (1, ⟨z, hz⟩)).property
  have hi (z : ℂ) (hz : z ∈ ball w C) : f (g z) = z := by
    rw [hval z hz]
    simpa [G] using hlift ⟨z, hz⟩ 1
  refine ⟨g, ?_, hm, hi⟩
  intro z hz
  have d := (hd.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
  have inv := d.of_local_left_inverse (hg.continuousAt (isOpen_ball.mem_nhds hz))
    (hn (g z) (hm hz)) (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun y hy => hi y hy))
  exact inv.differentiableAt.differentiableWithinAt

/-- The projection on an escaping ray bounds the distance from the chosen center. -/
theorem projected_clearance_le_dist {t : ℝ} {ξ w : ℂ} (hξ : ‖ξ‖ = 1) :
    t - (w * starRingEnd ℂ ξ).re ≤ dist ((t : ℂ) * ξ) w := by
  have e : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]
    norm_num
  have h := Complex.re_le_norm ((((t : ℂ) * ξ) - w) * starRingEnd ℂ ξ)
  rw [norm_mul, Complex.norm_conj, hξ, mul_one, sub_mul, mul_assoc, e, mul_one,
    Complex.sub_re, Complex.ofReal_re] at h
  simpa only [dist_eq_norm] using h

end Bloch
