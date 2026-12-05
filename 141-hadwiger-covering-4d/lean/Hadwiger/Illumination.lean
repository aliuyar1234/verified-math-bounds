import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace Hadwiger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points which can enter the interior in a positive step in direction u. -/
def light (K : Set E) (u : E) : Set E :=
  {x | ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K}

theorem isOpen_light (K : Set E) (u : E) : IsOpen (light K u) := by
  rw [show light K u = ⋃ t : Set.Ioi (0 : ℝ), (fun x : E => x + t.val • u) ⁻¹' interior K by
    ext x; simp [light]]
  exact isOpen_iUnion fun t => isOpen_interior.preimage (continuous_id.add continuous_const)

theorem interior_subset_light (K : Set E) (u : E) : interior K ⊆ light K u := by
  intro x hx
  have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ interior K :=
    hc.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨t, ht, hxt⟩ := h.exists_gt
  exact ⟨t,ht,hxt⟩

theorem shorter_step {K : Set E} (hK : Convex ℝ K) {x u : E} (hx : x ∈ K)
    {t s : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : x + t • u ∈ interior K) :
    x + s • u ∈ interior K := by
  have htp : 0 < t := hs.trans_le hst
  have hratio : 0 < s / t := div_pos hs htp
  have hr : s / t ≤ 1 := (div_le_one htp).mpr hst
  have hc := hK.combo_interior_self_mem_interior ht hx hratio (sub_nonneg.mpr hr)
    (show s / t + (1 - s / t) = 1 by ring)
  rw [smul_add, smul_smul, div_mul_cancel₀ _ htp.ne', add_right_comm, ← add_smul] at hc
  simpa using hc

/-- Compactness makes the step length uniform over the body. -/
theorem exists_uniform_step {ι : Type*} [Nonempty ι] {K : Set E}
    (hk : IsCompact K) (hc : Convex ℝ K) (u : ι → E)
    (hu : ∀ x ∈ frontier K, ∃ i, x ∈ light K (u i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, ∃ i, x + t • u i ∈ interior K := by
  classical
  let V (t : Set.Ioi (0 : ℝ)) : Set E :=
    Kᶜ ∪ ⋃ i, (fun x : E => x + t.val • u i) ⁻¹' interior K
  have ho (t) : IsOpen (V t) :=
    hk.isClosed.isOpen_compl.union (isOpen_iUnion fun i =>
      isOpen_interior.preimage (continuous_id.add continuous_const))
  have cov : K ⊆ ⋃ t, V t := by
    intro x hx
    obtain ⟨i, t, ht, hxt⟩ : ∃ i, x ∈ light K (u i) := by
      by_cases hi : x ∈ interior K
      · exact ⟨Classical.arbitrary ι, interior_subset_light _ _ hi⟩
      · exact hu x ⟨subset_closure hx, hi⟩
    exact mem_iUnion.mpr ⟨⟨t,ht⟩, Or.inr (mem_iUnion.mpr ⟨i,hxt⟩)⟩
  have mono {s t : Set.Ioi (0 : ℝ)} (hst : s ≤ t) : V t ⊆ V s := by
    intro x hx
    by_cases h : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hx.resolve_left (by simpa using h))
      exact Or.inr (mem_iUnion.mpr ⟨i, shorter_step hc h s.property hst hi⟩)
    · exact Or.inl h
  obtain ⟨t,ht⟩ := hk.elim_directed_cover V ho cov
    (fun s t => ⟨min s t, mono (min_le_left _ _), mono (min_le_right _ _)⟩)
  exact ⟨t, t.property, fun x hx => mem_iUnion.mp ((ht hx).resolve_left (by simpa using hx))⟩

/-- A fixed family of illuminating directions gives the same number of
translates of one strictly smaller homothetic copy. -/
theorem homothet_of_illumination {ι : Type*} [Nonempty ι] {K : Set E}
    (hk : IsCompact K) (hc : Convex ℝ K) (u : ι → E)
    (hu : ∀ x ∈ frontier K, ∃ i, x ∈ light K (u i)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ v : ι → E,
      K ⊆ ⋃ i, (fun x => lam • x + v i) '' K := by
  obtain ⟨t, ht, cover⟩ := exists_uniform_step hk hc u hu
  have expand : ∀ᶠ r : ℝ in 𝓝 1, ∀ x ∈ K, ∃ i, r • x + t • u i ∈ interior K := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i, hi⟩ := cover x hx
    have hc' : Continuous (fun z : ℝ × E => z.1 • z.2 + t • u i) := by fun_prop
    have h := hc'.continuousAt (x := (1,x)) |>.eventually_mem
      (isOpen_interior.mem_nhds (by simpa using hi))
    exact h.mono fun z hz => ⟨i,hz⟩
  obtain ⟨r, hr, hrc⟩ := expand.exists_gt
  have hr' : 1 < r := hr
  have hp : 0 < r := zero_lt_one.trans hr'
  refine ⟨r⁻¹, inv_pos.mpr hp, (inv_lt_one₀ hp).mpr hr', fun i => -(r⁻¹ • (t • u i)), ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hrc x hx
  refine mem_iUnion.mpr ⟨i, r • x + t • u i, interior_subset hi, ?_⟩
  simp [smul_add, smul_smul, hp.ne']

/-- Converse for arbitrary nontrivial normed real spaces. -/
theorem illumination_of_homothet [Nontrivial E] {ι : Type*} {K : Set E}
    (hc : Convex ℝ K) (hint : (interior K).Nonempty) {lam : ℝ} (hp : 0 < lam)
    (hl : lam < 1) (v : ι → E) (cov : K ⊆ ⋃ i, (fun x => lam • x + v i) '' K)
    (hclosed : IsClosed K) : ∃ u : ι → E, (∀ i, u i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i, x ∈ light K (u i) := by
  classical
  obtain ⟨o, ho⟩ := hint
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let d (i : ι) := (1 - lam) • o - v i
  refine ⟨fun i => if d i = 0 then w else d i, fun i => by dsimp only; split <;> assumption, ?_⟩
  intro x hx
  obtain ⟨i, y, hy, eq⟩ := mem_iUnion.mp (cov (hclosed.frontier_subset hx))
  have hmem : x + d i ∈ interior K := by
    rw [← eq]
    convert hc.combo_self_interior_mem_interior hy ho hp.le (sub_pos.mpr hl) (by ring) using 1
    dsimp [d]
    abel
  have hn : d i ≠ 0 := fun h => hx.2 (by simpa [h] using hmem)
  exact ⟨i,1,zero_lt_one,by simpa [hn] using hmem⟩

end Hadwiger
