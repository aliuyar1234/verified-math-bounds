import AmbidextrousSofa.Strips
import AmbidextrousSofa.Schedule

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory Real Schedule

noncomputable def screeningThreshold : ℝ := 16499/10000

private theorem threshold_sine : 1 < screeningThreshold * sin (Schedule.angle 17) := by
  rw [angle_sin, at_seventeen.2]
  norm_num [screeningThreshold]

private theorem threshold_large {s : Set Plane}
    (h : ENNReal.ofReal screeningThreshold ≤ volume s) :
    ENNReal.ofReal (sqrt 2) < volume s := by
  apply lt_of_lt_of_le _ h
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sqrt_nonneg 2) |>.mpr
  unfold screeningThreshold
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem middle_angle_lower {x : ℝ} (bar : -(π/4) < x)
    (hs : screeningThreshold * |cos x| ≤ 1) : π/2-Schedule.angle 17 < x := by
  by_contra! h
  have hh := angle17_le_quarter
  have hab : |x| ≤ π/2-Schedule.angle 17 := abs_le.mpr ⟨by linarith, h⟩
  have hc := strictAntiOn_cos.antitoneOn (show |x| ∈ Icc 0 π from
    ⟨abs_nonneg _, by linarith [(angle_range 17).1, pi_pos]⟩)
    (show π/2-Schedule.angle 17 ∈ Icc 0 π from
    ⟨by linarith [(angle_range 17).2], by linarith [(angle_range 17).1, pi_pos]⟩) hab
  rw [cos_pi_div_two_sub, cos_abs] at hc
  have hp := mul_le_mul_of_nonneg_left (hc.trans (le_abs_self _))
    (by norm_num [screeningThreshold] : 0 ≤ screeningThreshold)
  linarith only [hp, hs, threshold_sine]

private theorem exit_angle_upper {x : ℝ} (bar : x < 3*π/4)
    (hs : screeningThreshold * |sin x| ≤ 1) : x < Schedule.angle 17 := by
  by_contra! h
  let y := min x (π-x)
  have hy : Schedule.angle 17 ≤ y := le_min h (by linarith [angle17_le_quarter])
  have hy' : y ≤ π/2 := by
    by_cases h' : x ≤ π/2
    · exact (min_le_left ..).trans h'
    · exact (min_le_right ..).trans (by linarith)
  have he : sin y = sin x := by rcases min_choice x (π-x) with h' | h' <;> simp [y, h']
  have hs' := strictMonoOn_sin.monotoneOn (show Schedule.angle 17 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [(angle_range 17).1, pi_pos], (angle_range 17).2.le⟩)
    (show y ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [(angle_range 17).1, pi_pos], hy'⟩) hy
  rw [he] at hs'
  have hp := mul_le_mul_of_nonneg_left (hs'.trans (le_abs_self _))
    (by norm_num [screeningThreshold] : 0 ≤ screeningThreshold)
  linarith only [hp, hs, threshold_sine]

/-- Endpoints used to classify the 64 motion cases. Minimality records the
strict inequality at every earlier cut, in particular the preceding one. -/
structure OrientationCase (m : Motion) (s : Set Plane) (gap : ℝ)
    (mid exit : Fin 8) (u v : I) : Prop where
  chronological : u ≤ v
  mid₁ : u ∈ m.Times s middleStrip
  mid₂ : v ∈ m.Times s middleStrip
  middle_lower : π/2 - Schedule.angle (cut mid) ≤ min (m.angle u) (m.angle v)
  middle_earlier : ∀ i < mid, min (m.angle u) (m.angle v) < π/2 - Schedule.angle (cut i)
  exit_upper : m.angle 1 ≤ Schedule.angle (cut exit)
  exit_earlier : ∀ i < exit, Schedule.angle (cut i) < m.angle 1
  first_poses : ∀ k ≤ (cut mid).rev, ∃ t ∈ m.Times s firstHall, m.angle t = Schedule.angle k
  second_poses : ∀ k, cut exit ≤ k → k ≤ (cut mid).rev →
    ∃ t ∈ m.Times s (secondHall gap), m.angle t = Schedule.angle k

theorem Motion.orientation_cases {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s)
    (large : ENNReal.ofReal screeningThreshold ≤ volume s) :
    ∃ mid exit u v, OrientationCase m s g mid exit u v := by
  classical
  obtain ⟨u, v, huv, hu, hv, hfirst, hsecond⟩ := m.middle_visits h
  have hl := threshold_large large
  have hmid (t : I) (h' : t ∈ m.Times s middleStrip) : π/2-Schedule.angle 17 < m.angle t :=
    middle_angle_lower (m.angle_confined h hs hl t).1 (m.middle_slope h large h')
  have hex := exit_angle_upper (m.angle_confined h hs hl 1).2 (m.exit_slope h large)
  let mids : Finset (Fin 8) := Finset.univ.filter fun i =>
    π/2-Schedule.angle (cut i) ≤ min (m.angle u) (m.angle v)
  let exits : Finset (Fin 8) := Finset.univ.filter fun i => m.angle 1 ≤ Schedule.angle (cut i)
  have hm : mids.Nonempty := ⟨7, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [last_cut]; exact le_min (hmid u hu).le (hmid v hv).le⟩⟩
  have he : exits.Nonempty := ⟨7, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [last_cut]; exact hex.le⟩⟩
  let i := mids.min' hm
  let j := exits.min' he
  have hi := (Finset.mem_filter.mp (mids.min'_mem hm)).2
  have hj := (Finset.mem_filter.mp (exits.min'_mem he)).2
  refine ⟨i, j, u, v, huv, hu, hv, hi, ?_, hj, ?_, ?_, ?_⟩
  · intro k hk
    by_contra! hin
    exact (not_le_of_gt hk) (mids.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩))
  · intro k hk
    by_contra! hin
    exact (not_le_of_gt hk) (exits.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩))
  · intro k hk
    have hh := angle_mono hk
    rw [angle_rev] at hh
    obtain ⟨t, htu, hθ⟩ := intermediate_value_Icc (show (0 : I) ≤ u from bot_le)
      m.angle.continuous.continuousOn (show Schedule.angle k ∈ Icc (m.angle 0) (m.angle u) from
        ⟨h.startsStraight ▸ (angle_range k).1.le, hh.trans (hi.trans (min_le_left ..))⟩)
    exact ⟨t, hfirst t htu.2, hθ⟩
  · intro k hlo hhi
    have hh := angle_mono hhi
    rw [angle_rev] at hh
    obtain ⟨t, htv, hθ⟩ := intermediate_value_Icc' (show v ≤ (1 : I) from le_top)
      m.angle.continuous.continuousOn (show Schedule.angle k ∈ Icc (m.angle 1) (m.angle v) from
        ⟨hj.trans (angle_mono hlo), hh.trans (hi.trans (min_le_right ..))⟩)
    exact ⟨t, hsecond t htv.1, hθ⟩

end AmbidextrousSofa
