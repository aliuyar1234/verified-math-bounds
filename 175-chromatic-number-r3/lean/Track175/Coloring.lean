module

public import Track175.Density

@[expose] public section

noncomputable section
namespace Track175
open Set MeasureTheory Filter
open scoped ENNReal

/-- This covers overlaps and an exceptional set of volume zero. -/
theorem one_le_sum_fraction {k : ℕ} (E : Fin k → Set Space)
    (cover : ∀ᵐ x ∂volume, ∃ i, x ∈ E i) (x : Space) {a : ℝ} (ha : 0 < a) :
    1 ≤ ∑ i, fraction (E i) x a := by
  have h : volume (cube x a) ≤ ∑ i, volume (E i ∩ cube x a) := by
    refine le_trans (measure_mono_ae ?_) (measure_iUnion_fintype_le volume
      (fun i => E i ∩ cube x a))
    filter_upwards [cover] with y hy
    obtain ⟨i, hi⟩ := hy
    exact fun hmem => mem_iUnion.mpr ⟨i, hi, hmem⟩
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin k)), volume (E i ∩ cube x a) ≠ ∞ :=
    fun i _ => slice_finite _ _ _
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h
  rw [cube_real x ha.le, ENNReal.toReal_sum hfin] at hr
  simp only [fraction, ← Finset.sum_div]
  exact (one_le_div (pow_pos ha 3)).mpr hr

/-- The palette inequality applies even if the classes are not disjoint. -/
theorem palette_inequality {k : ℕ} (E : Fin k → Set Space)
    (hE : ∀ i, Admissible (E i)) (cover : ∀ᵐ x ∂volume, ∃ i, x ∈ E i) :
    1 ≤ (k : ℝ) * m₁ := by
  by_contra! h
  have he : ∃ t : ℝ, m₁ < t ∧ (k : ℝ) * t < 1 := by
    have hc : Continuous (fun t : ℝ => (k : ℝ) * t) := continuous_const.mul continuous_id
    exact ((show ∀ᶠ t : ℝ in nhdsWithin m₁ (Ioi m₁), m₁ < t from self_mem_nhdsWithin).and
      ((hc.continuousWithinAt (s := Ioi m₁) (x := m₁)).eventually
        (gt_mem_nhds h))).exists
  obtain ⟨t, ht, hkt⟩ := he
  have hev : ∀ᶠ a : ℝ in atTop, ∀ i, bestFraction (E i) a < t :=
    eventually_all.mpr fun i => eventually_lt_of_limsup_lt
      ((upper_le_m₁ (hE i)).trans_lt ht) (best_bounded _)
  obtain ⟨a, ha, hall⟩ := ((eventually_gt_atTop 0).and hev).exists
  apply hkt.not_ge
  calc
    1 ≤ ∑ i, fraction (E i) 0 a := one_le_sum_fraction E cover 0 ha
    _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ =>
      (fraction_le_best _ _ ha).trans (hall i).le
    _ = (k : ℝ) * t := by simp

theorem coloring_lower_bound {k : ℕ} (hk : (k : ℝ) * m₁ < 1) :
    (↑(k + 1) : ℕ∞) ≤ χₘ := by
  apply le_iInf
  rintro ⟨n, c, hc⟩
  change (↑(k + 1) : ℕ∞) ≤ (n : ℕ∞)
  rw [ENat.natCast_le_natCast]
  by_contra! hn
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ hn
  have hp := palette_inequality (fun i => {x | c x = i})
    (fun i => ⟨hc.1 i, fun x hx y hy hxy => hc.2 x y hxy
      ((show c x = i from hx).trans (show c y = i from hy).symm)⟩)
    (Eventually.of_forall fun x => ⟨c x, rfl⟩)
  rcases le_total m₁ 0 with hneg | hpos
  · exact one_pos.not_ge (hp.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg))
  · exact hk.not_ge (hp.trans (mul_le_mul_of_nonneg_right hn' hpos))

theorem no_eight_conull_of_density (h : m₁ ≤ 1241 / 10000)
    (E : Fin 8 → Set Space) (hE : ∀ i, Admissible (E i)) :
    ¬ (∀ᵐ x ∂volume, ∃ i, x ∈ E i) := by
  intro cover
  have hp := palette_inequality E hE cover
  norm_num at hp
  linarith

theorem nine_of_density (h : m₁ ≤ 1241 / 10000) : 9 ≤ χₘ := by
  have hk : (↑(8 : ℕ) : ℝ) * m₁ < 1 := by norm_num; linarith
  simpa using coloring_lower_bound hk

end Track175
