module

public import Track175.Density

@[expose] public section

noncomputable section
namespace Track175
open Set MeasureTheory Filter Topology
open scoped ENNReal

/-- On a compact independent set the distance set uniformly misses one. -/
theorem compact_gap {K : Set Space} (hK : IsCompact K) (hi : Independent K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y ∈ K, ε ≤ |dist x y - 1| := by
  obtain ⟨ε, hε, h⟩ := (hK.prod hK).exists_forall_le'
    (f := fun z : Space × Space => |dist z.1 z.2 - 1|)
    (continuous_dist.sub continuous_const).abs.continuousOn (a := 0)
    (fun z hz => abs_pos.mpr (sub_ne_zero.mpr (hi z.1 hz.1 z.2 hz.2)))
  exact ⟨ε, hε, fun x hx y hy => h (x,y) ⟨hx,hy⟩⟩

/-- The extra two units separate neighboring copies in a periodic extension. -/
def CompactBound (b : ℝ) : Prop :=
  ∀ (x : Space) (a : ℝ), 0 < a → ∀ K ⊆ cube x a, IsCompact K → Independent K →
    (volume K).toReal ≤ b * (a + 2)^3

/-- Inner regularity removes the compactness restriction, using a Borel core
inside the original set so pointwise independence is preserved. -/
theorem slice_bound {b : ℝ} (hb : 0 ≤ b) (h : CompactBound b) {E : Set Space}
    (hE : Admissible E) (x : Space) {a : ℝ} (ha : 0 < a) :
    (volume (E ∩ cube x a)).toReal ≤ b * (a + 2)^3 := by
  by_contra! hbig
  obtain ⟨A, hA, hm, he⟩ :=
    (hE.1.inter (measurable_cube x a).nullMeasurableSet).exists_measurable_subset_ae_eq
  have hp : 0 ≤ b * (a + 2)^3 := mul_nonneg hb (pow_nonneg (by linarith) _)
  have ht := (ENNReal.ofReal_lt_iff_lt_toReal hp (slice_finite E x a)).mpr hbig
  rw [← measure_congr he] at ht
  obtain ⟨K, hKA, hK, hgt⟩ := hm.exists_lt_isCompact ht
  have hs := hKA.trans hA
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hp hK.measure_ne_top).mp hgt).not_ge
    (h x a ha K (hs.trans inter_subset_right) hK (hE.2.mono (hs.trans inter_subset_left)))

theorem fraction_of_compact {b : ℝ} (hb : 0 ≤ b) (h : CompactBound b) {E : Set Space}
    (hE : Admissible E) {a : ℝ} (ha : 0 < a) :
    bestFraction E a ≤ b * (1 + 2 / a)^3 := by
  apply ciSup_le
  intro x
  calc
    fraction E x a ≤ (b * (a + 2)^3) / a^3 :=
      div_le_div_of_nonneg_right (slice_bound hb h hE x ha) (pow_nonneg ha.le _)
    _ = _ := by field_simp

theorem upper_of_compact {b : ℝ} (hb : 0 ≤ b) (h : CompactBound b) {E : Set Space}
    (hE : Admissible E) : upperBanachDensity E ≤ b := by
  have ht : Tendsto (fun a : ℝ => b * (1 + 2 / a)^3) atTop (𝓝 b) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id.const_div_atTop (2 : ℝ))).pow 3).const_mul b
  exact (limsup_le_limsup ((eventually_gt_atTop 0).mono fun _ ha =>
    fraction_of_compact hb h hE ha) (best_cobounded E) ht.isBoundedUnder_le).trans_eq ht.limsup_eq

theorem m₁_of_compact {b : ℝ} (hb : 0 ≤ b) (h : CompactBound b) : m₁ ≤ b :=
  m₁_le_iff.mpr fun _ hE => upper_of_compact hb h hE

end Track175
