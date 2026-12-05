import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace Hadwiger

/-- An open set containing all maximal contacts contains a uniform closed cap. -/
theorem compact_cap {E : Type*} [TopologicalSpace E] {K U : Set E} (hk : IsCompact K)
    (hu : IsOpen U) (f : E → ℝ) (hf : Continuous f) (b : ℝ)
    (hbound : ∀ x ∈ K, f x ≤ b) (hcontact : ∀ x ∈ K, f x = b → x ∈ U) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x ∈ K, b - delta ≤ f x → x ∈ U := by
  by_cases hn : (K \ U).Nonempty
  · obtain ⟨p,hp,hmax⟩ := (hk.diff hu).exists_isMaxOn hn hf.continuousOn
    have hlt : f p < b := lt_of_le_of_ne (hbound p hp.1) (fun h => hp.2 (hcontact p hp.1 h))
    refine ⟨(b - f p)/2, by linarith, fun x hx hcut => ?_⟩
    by_contra hm
    have h := hmax (show x ∈ K \ U from ⟨hx,hm⟩)
    dsimp at h
    linarith
  · exact ⟨1,zero_lt_one, fun x hx _ => by by_contra h; exact hn ⟨x,hx,h⟩⟩

/-- A relative-interior upper contact can be moved toward an interior point
to produce an interior point on every sufficiently close retreated facet. -/
theorem retreated_upper_facet {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    {o c : Fin n → ℝ} (ho : o ∈ interior K) (hck : c ∈ K) (i : Fin n)
    (hci : c i = 1) (hoi : o i < 1)
    (hothers : ∀ j, j ≠ i → 0 < c j ∧ c j < 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ p ∈ interior K, p i = 1-δ ∧
      ∀ j, j ≠ i → 0 < p j ∧ p j < 1-δ := by
  let a (δ : ℝ) := δ / (1 - o i)
  let p (δ : ℝ) := a δ • o + (1-a δ) • c
  have hp0 : p 0 = c := by simp [p,a]
  have cont : Continuous p := by dsimp [p,a]; fun_prop
  have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j, j ≠ i → 0 < p δ j ∧ p δ j < 1-δ := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact .of_forall fun _ h' => (h' h).elim
    · have hpj : Continuous (fun t => p t j) := (continuous_apply j).comp cont
      have h₁ := ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun _ : ℝ => (0 : ℝ)) (g := fun δ => p δ j)
        continuous_const.continuousAt hpj.continuousAt (by simpa [hp0] using (hothers j h).1)
      have h₂ := ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun δ => p δ j) (g := fun δ => 1-δ)
        hpj.continuousAt (continuous_const.sub continuous_id).continuousAt
        (by simpa [hp0] using (hothers j h).2)
      filter_upwards [h₁,h₂] with t ht hu using fun _ => ⟨ht,hu⟩
  have hbase : 0 < 1-o i := sub_pos.mpr hoi
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds,
    (Ioo_mem_nhdsGT hbase : Ioo (0 : ℝ) (1-o i) ∈ 𝓝[>] 0)] with δ hδ hsmall
  have ha : 0 < a δ := div_pos hsmall.1 hbase
  have ha' : a δ ≤ 1 := (div_le_one hbase).mpr hsmall.2.le
  refine ⟨p δ,hc.combo_interior_self_mem_interior ho hck ha (sub_nonneg.mpr ha') (by ring),?_,hδ⟩
  simp [p,a,hci,smul_eq_mul]
  field_simp [hbase.ne']
  ring

end Hadwiger
