import Hadwiger.Rays
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Metric
open scoped Topology

namespace Hadwiger

variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Unit tangent directions described by all supporting linear functionals. -/
def unitTangents (K : Set (Space n)) (c : Space n) : Set (Space n) :=
  {v | ‖v‖ = 1 ∧ ∀ f : Space n →L[ℝ] ℝ, (∀ x ∈ K, f x ≤ f c) → f v ≤ 0}

theorem compact_unitTangents (K : Set (Space n)) (c : Space n) :
    IsCompact (unitTangents K c) := by
  let S := sphere (0 : Space n) 1
  have heq : unitTangents K c = S ∩ ⋂ (f : Space n →L[ℝ] ℝ) (_ : ∀ x ∈ K, f x ≤ f c),
      {v | f v ≤ 0} := by
    ext v
    simp [unitTangents,S]
  rw [heq]
  exact (isCompact_sphere _ _).inter_right (isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le f.continuous continuous_const)

/-- Quantitative sharpness at a facet contact. -/
def Sharp (K : Set (Space n)) (c : Space n) (i : Fin n) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ y ∈ K, e * ‖y-c‖ ≤ |y i - c i|

private theorem sharp_of_no_tangent {K : Set (Space n)} {c : Space n} {i : Fin n}
    (none : ∀ v ∈ unitTangents K c, v i ≠ 0) : Sharp K c i := by
  let S := unitTangents K c
  obtain ⟨e,he,hl⟩ : ∃ e : ℝ, 0 < e ∧ ∀ v ∈ S, e ≤ |v i| := by
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hm⟩ := (compact_unitTangents K c).exists_isMinOn h
        ((continuous_apply i).abs.continuousOn)
      exact ⟨|v i|,abs_pos.mpr (none v hv),fun z hz => hm hz⟩
    · exact ⟨1,zero_lt_one,fun z hz => (h ⟨z,hz⟩).elim⟩
  refine ⟨e,he,fun y hy => ?_⟩
  by_cases eq : y = c
  · simp [eq]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  let v := ‖y-c‖⁻¹ • (y-c)
  have hv : v ∈ S := by
    constructor
    · simp [v, norm_smul, hp.ne']
    · intro f hf
      simpa [v] using (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
        (sub_nonpos.mpr (hf y hy)))
  have hb := hl v hv
  apply (le_div_iff₀ hp).mp
  simpa [v,Pi.smul_apply,smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hp] using hb

/-- A missed facet contact must be sharp. The body may extend beyond the
cube, as happens after the four upper cuts. -/
theorem sharp_of_missed_contact {K : Set (Space n)} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {ι : Type*} (u : ι → Space n) {d : ℝ} {i : Fin n} {c : Space n} (hcf : c ∈ Cube d)
    (cover : ∀ y ∈ Cube d, y i = c i → (∃ j, j ≠ i ∧ OnSide d (y j)) →
      ∃ a, y ∈ light K (u a))
    (miss : ∀ a, c ∉ light K (u a)) : Sharp K c i := by
  apply sharp_of_no_tangent
  intro v hv hzero
  have hn : v ≠ 0 := by intro h; simpa [h] using hv.1
  obtain ⟨t,ht,hy,j,hj,hside⟩ := ray_to_side hcf (s := 0) le_rfl (v := -v)
    (by simpa using hcf) (neg_ne_zero.mpr hn)
  have hji : j ≠ i := by intro eq; subst j; exact hj (by simp [hzero])
  obtain ⟨a,ha⟩ := cover _ hy (by simp [hzero]) ⟨j,hji,hside⟩
  obtain ⟨f,hf,hs⟩ := separate_missed_light hc hi (miss a)
  have h := hs _ ha
  have htang := hv.2 f hf
  simp at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht htang]

end Hadwiger
