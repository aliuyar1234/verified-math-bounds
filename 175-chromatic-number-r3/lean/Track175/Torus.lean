module

public import Track175.Compact
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-! Compact periodization with a gap. All torus volumes are probabilities.
A displacement in three-space is divided by the physical period before reduction
modulo the integer lattice. -/
noncomputable section
namespace Track175

open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 3)
def haar : Measure Torus := volume

instance : Measure.IsAddHaarMeasure haar := by unfold haar; infer_instance
instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def wrap (p : ℝ) (v : Space) : Torus := fun i => ((v i / p : ℝ) : UnitAddCircle)

theorem wrap_add (p : ℝ) (v w : Space) : wrap p (v + w) = wrap p v + wrap p w := by
  ext i
  simp [wrap, add_div]

theorem continuous_wrap (p : ℝ) : Continuous (wrap p) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).div_const p)

def HasGap (p : ℝ) (A : Set Torus) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ A, ∀ v : Space, |‖v‖ - 1| < ε → z + wrap p v ∉ A

theorem periodic_gap {x : Space} {a : ℝ} (ha : 0 < a) {K : Set Space}
    (hs : K ⊆ cube x a) (hc : IsCompact K) (hi : Independent K) :
    HasGap (a + 2) (wrap (a + 2) '' K) := by
  obtain ⟨ε, hε, hg⟩ := compact_gap hc hi
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ v hv ⟨z, hz, he⟩
  have hp : 0 < a + 2 := by linarith
  have hv2 : ‖v‖ < 2 := by linarith [(abs_lt.mp (lt_min_iff.mp hv).2).2]
  rw [← wrap_add] at he
  have hvz : z = y + v := by
    ext i
    have hu := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at hu
    obtain ⟨hl, hr⟩ := abs_lt.mp (hu.trans_lt hv2)
    obtain ⟨hy₁, hy₂⟩ := mem_cube.mp (hs hy)
    obtain ⟨hz₁, hz₂⟩ := mem_cube.mp (hs hz)
    have hsub : (((z i - (y i + v i)) / (a + 2) : ℝ) : UnitAddCircle) = 0 := by
      rw [sub_div, AddCircle.coe_sub, sub_eq_zero]
      exact congrFun he i
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    rw [zsmul_eq_mul, mul_one, eq_div_iff hp.ne'] at hn
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with hneg | hzero | hpos
      · have hb : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hb hp.le, hy₂ i, hz₁ i]
      · exact hzero
      · have hb : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [mul_le_mul_of_nonneg_right hb hp.le, hz₂ i, hy₁ i]
    rw [hn0, Int.cast_zero, zero_mul] at hn
    exact (sub_eq_zero.mp hn.symm)
  have h := hg z hz y hy
  rw [hvz, dist_eq_norm, add_sub_cancel_left] at h
  exact (lt_min_iff.mp hv).1.not_ge h

theorem measurable_reduce :
    Measurable (fun u : Fin 3 → ℝ => (fun i => (u i : UnitAddCircle))) :=
  Measurable.of_eval (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))

/-- The probability of a torus set can be evaluated in any fundamental cell. -/
theorem cell_formula {A : Set Torus} (hA : MeasurableSet A) (b : Fin 3 → ℝ) :
    haar A = volume ((fun u : Fin 3 → ℝ => (fun i => (u i : UnitAddCircle))) ⁻¹' A ∩
      {u | ∀ i, u i ∈ Ioc (b i) (b i + 1)}) := by
  let f : (Fin 3 → ℝ) → Torus := fun u i => (u i : UnitAddCircle)
  have hm : MeasurableSet (f ⁻¹' A) :=
    measurable_reduce hA
  unfold haar
  rw [← lintegral_indicator_one hA, UnitAddTorus.lintegral_preimage _ b]
  have hi : (fun u => (A.indicator (1 : Torus → ℝ≥0∞)) (f u)) =
      (f ⁻¹' A).indicator 1 := by
    funext u
    by_cases h : f u ∈ A <;> simp [indicator, h]
  change (∫⁻ u in _, A.indicator 1 (f u)) = _
  rw [hi, lintegral_indicator_one hm, Measure.restrict_apply hm]

theorem volume_le_periodic {x : Space} {a : ℝ} (ha : 0 < a) {K : Set Space}
    (hs : K ⊆ cube x a) (hc : IsCompact K) :
    (volume K).toReal / (a + 2)^3 ≤ (haar (wrap (a + 2) '' K)).toReal := by
  let p := a + 2
  have hp : 0 < p := by unfold p; linarith
  let b := fun i => (x i - 1) / p
  let A := wrap p '' K
  have hm : MeasurableSet A := (hc.image (continuous_wrap p)).measurableSet
  have h : volume ((p • ·) ⁻¹' K) ≤ haar A := by
    have hcell : MeasurableSet {u : Fin 3 → ℝ | ∀ i, u i ∈ Ioc (b i) (b i + 1)} :=
      MeasurableSet.univ_pi' fun i => measurableSet_Ioc
    rw [cell_formula hm b, ← (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      ((measurable_reduce hm).inter hcell).nullMeasurableSet]
    apply measure_mono
    intro y hy
    change p • y ∈ K at hy
    refine ⟨⟨p • y, hy, ?_⟩, ?_⟩
    · funext i
      simp only [wrap, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hp.ne']
    · intro i
      obtain ⟨hy₁, hy₂⟩ := mem_cube.mp (hs hy)
      specialize hy₁ i
      specialize hy₂ i
      simp only [PiLp.smul_apply, smul_eq_mul] at hy₁ hy₂
      change y i ∈ Ioc ((x i - 1) / p) ((x i - 1) / p + 1)
      constructor
      · rw [div_lt_iff₀ hp]
        linarith
      · rw [← sub_le_iff_le_add, le_div_iff₀ hp]
        dsimp [p] at *
        linarith
  rw [Measure.addHaar_preimage_smul volume hp.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hp 3))] at h
  have hr := ENNReal.toReal_mono (measure_ne_top haar A) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hp 3).le),
    mul_comm, ← div_eq_mul_inv] at hr
  exact hr

def PeriodicBound (b : ℝ) : Prop :=
  ∀ p : ℝ, 2 < p → ∀ A : Set Torus, IsCompact A → HasGap p A → (haar A).toReal ≤ b

theorem PeriodicBound.compact {b : ℝ} (h : PeriodicBound b) : CompactBound b := by
  intro x a ha K hs hc hi
  apply (div_le_iff₀ (pow_pos (show 0 < a + 2 by linarith) 3)).mp
  exact (volume_le_periodic ha hs hc).trans
    (h _ (by linarith) _ (hc.image (continuous_wrap _)) (periodic_gap ha hs hc hi))

theorem m₁_of_periodic {b : ℝ} (hb : 0 ≤ b) (h : PeriodicBound b) : m₁ ≤ b :=
  m₁_of_compact hb h.compact

end Track175
