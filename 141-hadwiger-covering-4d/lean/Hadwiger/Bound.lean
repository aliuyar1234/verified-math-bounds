import Hadwiger.Position
import Hadwiger.FacetCover
import Hadwiger.Caps

open Set Filter
open scoped Topology

namespace Hadwiger

def exceptional {K : Set Point} (p : Position K) (i : Fin 4) : Prop :=
  Sharp K (p.high i) i ∧ RelSide 1 (p.high i) i

private theorem top_light {K : Set Point} (p : Position K) {o : Point}
    (ho : o ∈ interior K) (i : Fin 4) :
    o - p.high i ≠ 0 ∧ p.high i ∈ light K (o - p.high i) := by
  constructor
  · intro h
    have e := congrFun (sub_eq_zero.mp h) i
    exact (interior_cube_coords p.cube ho i).2.ne (e.trans (p.high_one i))
  · exact ⟨1,zero_lt_one,by simpa using ho⟩

theorem positioned_three_exceptional_illumination {K : Set Point} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (p : Position K) {j : Fin 4} (hj : ¬ exceptional p j) :
    ∃ v : Fin 92 → Point, (∀ a, v a ≠ 0) ∧ ∀ x ∈ K, ∃ a, x ∈ light K (v a) := by
  classical
  obtain ⟨u,hn,hsk⟩ := strict_skeleton_lights hc hi p.chords
  obtain ⟨o,ho⟩ := hi
  let I := {i : Fin 4 // exceptional p i}
  let v : Fin 89 ⊕ I → Point := Sum.elim u (fun i => o - p.high i.val)
  have sk (x) (hx : SkeletonAt 1 x) : ∃ a, x ∈ light K (v a) := by
    obtain ⟨i,hi⟩ := hsk x hx
    exact ⟨Sum.inl i,hi⟩
  have lower (i) : ∃ a, p.low i ∈ light K (v a) :=
    covered_unless_exceptional hc ⟨o,ho⟩ v sk (p.cube (p.lower i)) i (Or.inl (p.low_zero i))
      (fun h => p.regular i h.1)
  have upper (i) : ∃ a, p.high i ∈ light K (v a) := by
    by_cases h : exceptional p i
    · exact ⟨Sum.inr ⟨i,h⟩,(top_light p ho i).2⟩
    · exact covered_unless_exceptional hc ⟨o,ho⟩ v sk (p.cube (p.upper i)) i
        (Or.inr (p.high_one i)) h
  have count : Fintype.card I < 4 := by simpa [I] using Fintype.card_subtype_lt hj
  apply pad_lights (ι := Fin 89 ⊕ I) (by simp; omega) v
  · rintro (a | a)
    exact hn a
    exact (top_light p ho a).1
  · have fill := cube_fill hc v (p.lower 0) (p.cube (p.lower 0)) (lower 0) (by
      intro y hy i h
      rcases h with hlo | hhi
      · exact facet_fill hc v sk (p.lower i) (p.cube (p.lower i)) i (Or.inl (p.low_zero i))
          (lower i) y hy (hlo.trans (p.low_zero i).symm)
      · exact facet_fill hc v sk (p.upper i) (p.cube (p.upper i)) i (Or.inr (p.high_one i))
          (upper i) y hy (hhi.trans (p.high_one i).symm))
    exact fun x hx => fill x (p.cube hx)

/-- Cutting the four sharp upper caps preserves every original lower contact set. -/
theorem lower_facets_preserved {K : Set Point} (hk : IsCompact K) (p : Position K)
    (all : ∀ i, exceptional p i) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : Fin 4, ∀ x ∈ K, x i = 0 → x ∈ Cube (1-δ) := by
  apply eventually_all.mpr
  intro i
  let S := K ∩ {x : Point | x i = 0}
  have compactS : IsCompact S := hk.inter_right (isClosed_eq (continuous_apply i) continuous_const)
  have cut (j : Fin 4) : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, 1-e ≤ x j → x ∈ (∅ : Set Point) := by
    apply compact_cap compactS isOpen_empty (fun x => x j) (continuous_apply j) 1
      (fun x hx => (p.cube hx.1 j).2)
    intro x hx hxj
    obtain ⟨e,he,h⟩ := (all j).1
    have hs := h x hx.1
    rw [hxj,p.high_one j,sub_self,abs_zero] at hs
    have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hs he) (norm_nonneg _)))
    have hxi : x i = 0 := hx.2
    by_cases hij : i = j
    · subst j
      linarith
    · have hp := ((all j).2 i hij).1
      rw [← eq,hxi] at hp
      exact hp.false
  choose e he hcut using cut
  have limits : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, δ < e j := eventually_all.mpr
    fun j => (gt_mem_nhds (he j)).filter_mono nhdsWithin_le_nhds
  filter_upwards [limits] with δ hδ
  intro x hx hxi j
  refine ⟨(p.cube hx j).1,?_⟩
  have h := hcut j x ⟨hx,hxi⟩
  have : x j < 1-e j := lt_of_not_ge h
  linarith [hδ j]

theorem positioned_four_cap_illumination {K : Set Point} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (p : Position K) (all : ∀ i, exceptional p i) :
    ∃ v : Fin 92 → Point, (∀ a, v a ≠ 0) ∧ ∀ x ∈ K, ∃ a, x ∈ light K (v a) := by
  classical
  obtain ⟨o,ho⟩ := hi
  let v (i : Fin 4) := o - p.high i
  have cap (i : Fin 4) : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ K, 1-e ≤ x i → x ∈ light K (v i) := by
    apply compact_cap hk (isOpen_light _ _) (fun x => x i) (continuous_apply i) 1
      (fun x hx => (p.cube hx i).2)
    intro x hx hxi
    obtain ⟨e,he,h⟩ := (all i).1
    have heq : x = p.high i := by
      have hb := h x hx
      rw [hxi,p.high_one i,sub_self,abs_zero] at hb
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hb he) (norm_nonneg _)))
    exact heq ▸ (top_light p ho i).2
  choose e he hcap using cap
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∀ i, δ < e i) ∧ (∀ i, p.low i ∈ Cube (1-δ)) ∧
      (∀ i : Fin 4, ∃ y ∈ interior K, y i = 1-δ ∧ RelSide (1-δ) y i) := by
    have first' : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < e i := eventually_all.mpr
      fun i => (gt_mem_nhds (he i)).filter_mono nhdsWithin_le_nhds
    have second : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, p.low i ∈ Cube (1-δ) :=
      (lower_facets_preserved hk p all).mono fun _ h i => h i _ (p.lower i) (p.low_zero i)
    have third : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : Fin 4, ∃ y ∈ interior K, y i = 1-δ ∧ RelSide (1-δ) y i :=
      eventually_all.mpr fun i => retreated_upper_facet hc ho (p.upper i) i (p.high_one i)
        (interior_cube_coords p.cube ho i).2 (all i).2
    exact first'.and (second.and third)
  obtain ⟨δ,⟨hcaps,hlows,htops⟩,hδ⟩ := (small.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  let d := 1-δ
  have hd : 0 < d := sub_pos.mpr hδ.2
  have hd' : d < 1 := sub_lt_self 1 hδ.1
  obtain ⟨u,hu,sk⟩ := retreated_skeleton_lights hc ⟨o,ho⟩ p.chords hd hd'
  have lower (i) : ∃ a, p.low i ∈ light K (u a) := covered_unless_exceptional hc ⟨o,ho⟩ u sk
    (hlows i) i (Or.inl (p.low_zero i)) (fun h => p.regular i h.1)
  have fill := cube_fill hc u (p.lower 0) (hlows 0) (lower 0) (by
    intro x hx i h
    rcases h with hlo | hhi
    · exact facet_fill hc u sk (p.lower i) (hlows i) i (Or.inl (p.low_zero i)) (lower i)
        x hx (hlo.trans (p.low_zero i).symm)
    · obtain ⟨y,hy,hyi,hyj⟩ := htops i
      have hcy : y ∈ Cube d := fun j => by
        by_cases hj : j = i
        · simpa [hj,hyi,d] using (show 0 ≤ 1-δ from hd.le)
        · exact ⟨(hyj j hj).1.le,(hyj j hj).2.le⟩
      exact facet_fill hc u sk (interior_subset hy) hcy i (Or.inr hyi)
        ⟨0,interior_subset_light K _ hy⟩ x hx (hhi.trans hyi.symm))
  let w : Fin 88 ⊕ Fin 4 → Point := Sum.elim u v
  apply pad_lights (ι := Fin 88 ⊕ Fin 4) (by decide) w
  · rintro (a | i)
    exact hu a
    exact (top_light p ho i).1
  · intro x hx
    by_cases h : x ∈ Cube d
    · obtain ⟨a,ha⟩ := fill x h
      exact ⟨Sum.inl a,ha⟩
    · obtain ⟨i,hi⟩ : ∃ i, d < x i := by
        by_contra! hle
        exact h (fun i => ⟨(p.cube hx i).1,hle i⟩)
      exact ⟨Sum.inr i,hcap i x hx (by dsimp [d] at hi; linarith [hcaps i])⟩

theorem positioned_illumination {K : Set Point} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (p : Position K) :
    ∃ u : Fin 92 → Point, (∀ a, u a ≠ 0) ∧ ∀ x ∈ K, ∃ a, x ∈ light K (u a) := by
  classical
  by_cases h : ∀ i, exceptional p i
  · exact positioned_four_cap_illumination hk hc hi p h
  · obtain ⟨i,hi'⟩ := not_forall.mp h
    exact positioned_three_exceptional_illumination hc hi p hi'

end Hadwiger
