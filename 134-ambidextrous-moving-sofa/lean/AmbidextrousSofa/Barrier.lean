import AmbidextrousSofa.Corridor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory

/-- Integrate a uniform bound on the horizontal slice lengths across a unit strip. -/
theorem area_le_of_horizontal_diameter {s : Set Plane} (hs : MeasurableSet s)
    {a w : ℝ} (strip : ∀ p ∈ s, p.2 ∈ Icc a (a + 1))
    (width : ∀ y x x', (x, y) ∈ s → (x', y) ∈ s → |x - x'| ≤ w) :
    volume s ≤ ENNReal.ofReal w := by
  classical
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  calc
    _ ≤ ∫⁻ y : ℝ, (Icc a (a+1)).indicator (fun _ => ENNReal.ofReal w) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Icc a (a+1)
      · rw [indicator_of_mem hy]
        apply (Real.volume_le_diam _).trans
        apply Metric.ediam_le_of_forall_dist_le
        intro x hx x' hx'
        exact (Real.dist_eq x x').symm ▸ width y x x' hx hx'
      · rw [indicator_of_notMem hy]
        have he : (fun x : ℝ => (x,y)) ⁻¹' s = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hy (strip (x,y) hx)
        simp [he]
    _ = _ := by simp [measurableSet_Icc]

theorem first_diagonal_width {p q : Plane} (hp : p ∈ firstHall) (hq : q ∈ firstHall)
    (line : p.1 + p.2 = q.1 + q.2) : |p.1 - q.1| ≤ 1 := by
  obtain ⟨px, py, h | h⟩ := hp <;> obtain ⟨qx, qy, k | k⟩ := hq <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem second_diagonal_width {p q : Plane} {g : ℝ} (hp : p ∈ secondHall g)
    (hq : q ∈ secondHall g) (line : p.1 + p.2 = q.1 + q.2) :
    |p.1 - q.1| ≤ 1 := by
  have h := first_diagonal_width hp hq (by dsimp; linarith)
  change |(1-p.1) - (1-q.1)| ≤ 1 at h
  rw [show (1-p.1)-(1-q.1) = -(p.1-q.1) by ring, abs_neg] at h
  exact h

theorem Motion.entry_strip {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) :
    ∀ p ∈ s, p.2 ∈ Icc (-(m.shift 0).2) (-(m.shift 0).2 + 1) := by
  intro p hp
  have he := (h.enters p hp).2
  change 0 ≤ (m.atTime 0 p).2 ∧ (m.atTime 0 p).2 ≤ 1 at he
  simp [Motion.atTime, place, h.startsStraight] at he
  exact ⟨by linarith [he.1], by linarith [he.2]⟩

/-- The diagonal barrier applies to either hallway and arbitrary translation. -/
theorem Motion.barrier_area {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s) (t : I)
    (barrier : m.angle t = -(Real.pi / 4) ∨ m.angle t = 3 * Real.pi / 4) :
    volume s ≤ ENNReal.ofReal (Real.sqrt 2) := by
  have ha : Real.cos (m.angle t) + Real.sin (m.angle t) = 0 ∧
      |Real.cos (m.angle t)| = Real.sqrt 2 / 2 := by
    rcases barrier with h | h
    · simp [h, Real.cos_pi_div_four, Real.sin_pi_div_four]
      positivity
    · rw [h, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp
      positivity
  apply area_le_of_horizontal_diameter hs.measurableSet (m.entry_strip h)
  intro y x x' hx hx'
  let p := m.atTime t (x,y)
  let q := m.atTime t (x',y)
  have he : p.1 + p.2 = q.1 + q.2 := by
    dsimp [p, q, atTime, place]
    linear_combination (x - x') * ha.1
  have hd : |p.1 - q.1| ≤ 1 := by
    rcases m.hall_cover h t with h₁ | h₂
    · exact first_diagonal_width (h₁ _ hx) (h₁ _ hx') he
    · exact second_diagonal_width (h₂ _ hx) (h₂ _ hx') he
  have hm : p.1 - q.1 = Real.cos (m.angle t) * (x-x') := by dsimp [p, q, atTime, place]; ring
  rw [hm, abs_mul, ha.2] at hd
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hh := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)
  have hid : (Real.sqrt 2)^2 * |x-x'| = 2 * |x-x'| := by rw [hr]
  nlinarith only [hh, hid]

theorem Motion.angle_confined {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s) (large : ENNReal.ofReal (Real.sqrt 2) < volume s)
    (t : I) : m.angle t ∈ Ioo (-(Real.pi/4)) (3*Real.pi/4) := by
  have h0 : (0 : I) ≤ t := bot_le
  constructor
  · by_contra! hlow
    have hg : -(Real.pi/4) ∈ Icc (m.angle t) (m.angle 0) :=
      ⟨hlow, by rw [h.startsStraight]; linarith [Real.pi_pos]⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc' h0 m.angle.continuous.continuousOn hg
    exact (not_le_of_gt large) (m.barrier_area h hs u (Or.inl hu))
  · by_contra! hhigh
    have hg : 3*Real.pi/4 ∈ Icc (m.angle 0) (m.angle t) :=
      ⟨by rw [h.startsStraight]; linarith [Real.pi_pos], hhigh⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc h0 m.angle.continuous.continuousOn hg
    exact (not_le_of_gt large) (m.barrier_area h hs u (Or.inr hu))

end AmbidextrousSofa
