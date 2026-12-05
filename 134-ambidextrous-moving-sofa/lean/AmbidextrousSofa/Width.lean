import AmbidextrousSofa.OrientationCases

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory Real Schedule

private theorem target_angles_separate :
    1 < screeningThreshold * |(si 17 : ℝ)| ∧
    1 < screeningThreshold * |(co 17 : ℝ)| := by
  rw [at_seventeen.1, at_seventeen.2]
  norm_num [screeningThreshold]

/-- At the seventeenth pose the body must meet the square at the elbow.
Otherwise connectedness forces it into a single unit strip. -/
theorem Motion.elbow_point {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsConnected s)
    (large : ENNReal.ofReal screeningThreshold ≤ volume s)
    {t : I} (ht : t ∈ m.Times s firstHall) (ha : m.angle t = Schedule.angle 17) :
    ∃ p ∈ s, (m.atTime t p).1 ∈ Icc 0 1 ∧ (m.atTime t p).2 ∈ Icc 0 1 := by
  classical
  let X := fun p => (m.atTime t p).1
  let Y := fun p => (m.atTime t p).2
  let V := X ⁻¹' Icc 0 1
  let H := Y ⁻¹' Icc 0 1
  have hcV : IsClosed V := isClosed_Icc.preimage (by dsimp [X, atTime, place]; fun_prop)
  have hcH : IsClosed H := isClosed_Icc.preimage (by dsimp [Y, atTime, place]; fun_prop)
  have covers : s ⊆ V ∪ H := by
    intro p hp
    obtain ⟨leX, leY, hx | hy⟩ := ht p hp
    · exact Or.inl ⟨hx, leX⟩
    · exact Or.inr ⟨leY, hy⟩
  have notV : ¬ s ⊆ V := by
    intro hv
    have hh := m.middle_slope h large (t := t) (fun p hp => hv hp)
    rw [ha, angle_cos] at hh
    exact (not_le_of_gt target_angles_separate.2) hh
  have notH : ¬ s ⊆ H := by
    intro hh
    have hl := stripPair_slope_bound (T := screeningThreshold) (a := sin (m.angle t))
      (b := cos (m.angle t)) (d := -(m.shift t).2) (y₀ := -(m.shift 0).2) large (by
        intro p hp
        have h₀ := m.entry_strip h p hp
        have hy := hh hp
        change 0 ≤ sin (m.angle t)*p.1 + cos (m.angle t)*p.2 + (m.shift t).2 ∧
          sin (m.angle t)*p.1 + cos (m.angle t)*p.2 + (m.shift t).2 ≤ 1 at hy
        exact ⟨h₀.1, h₀.2, by linarith [hy.1], by linarith [hy.2]⟩)
    rw [ha, angle_sin] at hl
    exact (not_le_of_gt target_angles_separate.1) hl
  obtain ⟨p,hp,hpV⟩ := not_subset.mp notV
  obtain ⟨q,hq,hqH⟩ := not_subset.mp notH
  obtain ⟨r, hr, hV, hH⟩ := isPreconnected_closed_iff.mp hs.isPreconnected V H hcV hcH covers
    ⟨q, hq, (covers hq).resolve_right hqH⟩ ⟨p, hp, (covers hp).resolve_left hpV⟩
  exact ⟨r, hr, hV, hH⟩

theorem Motion.seventeenth_pose {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s)
    (large : ENNReal.ofReal screeningThreshold ≤ volume s) :
    ∃ t ∈ m.Times s firstHall, m.angle t = Schedule.angle 17 := by
  obtain ⟨i, j, u, v, hc⟩ := m.orientation_cases h hs large
  have hidx : ∀ i : Fin 8, (17 : Fin 48) ≤ (cut i).rev := by decide +kernel
  exact hc.first_poses 17 (hidx i)

theorem Motion.horizontal_span_lt_five {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s) (conn : IsConnected s)
    (large : ENNReal.ofReal screeningThreshold ≤ volume s) :
    ∀ p ∈ s, ∀ q ∈ s, p.1-q.1 < 5 := by
  obtain ⟨t, ht, ha⟩ := m.seventeenth_pose h hs large
  obtain ⟨r, hr, hX, hY⟩ := m.elbow_point h conn large ht ha
  have hco : cos (m.angle t) = 2211/2789 := by rw [ha, angle_cos, at_seventeen.1]; norm_num
  have hsi : sin (m.angle t) = 1700/2789 := by rw [ha, angle_sin, at_seventeen.2]; norm_num
  intro p hp q hq
  have h₁ := (ht p hp).1
  have h₂ := (ht q hq).2.1
  have h₃ := hX.1
  have h₄ := hY.2
  change _ ≤ (1 : ℝ) at h₁ h₄
  change (0 : ℝ) ≤ _ at h₂ h₃
  simp only [atTime, place, hco, hsi] at h₁ h₂ h₃ h₄
  have yp := m.entry_strip h p hp
  have yq := m.entry_strip h q hq
  have yr := m.entry_strip h r hr
  linarith only [h₁, h₂, h₃, h₄, yp.2, yr.1, yr.2, yq.1, yq.2, yp.1]

/-- The area and elbow estimates give the exact reciprocal-width interval used
as the root of the certificate. -/
theorem Motion.width_box {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (hs : IsCompact s) (conn : IsConnected s)
    (large : ENNReal.ofReal screeningThreshold ≤ volume s) :
    ∃ a d : ℝ, Prod.fst '' s = Icc a (a+d) ∧ screeningThreshold ≤ d ∧ d < 5 ∧
      1/d ∈ Icc (1/5 : ℝ) (61/100) := by
  let xs := Prod.fst '' s
  have hc : IsCompact xs := hs.image continuous_fst
  have hn : xs.Nonempty := conn.nonempty.image _
  obtain ⟨a, ha⟩ := hc.exists_isLeast hn
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hn
  have he : xs = Icc a b :=
    Subset.antisymm (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩)
      ((conn.isPreconnected.image _ continuous_fst.continuousOn).Icc_subset ha.1 hb.1)
  obtain ⟨p, hp, hap⟩ := ha.1
  obtain ⟨q, hq, hbq⟩ := hb.1
  have hw := m.horizontal_span_lt_five h hs conn large q hq p hp
  change q.1 = b at hbq
  change p.1 = a at hap
  rw [hbq, hap] at hw
  have hu := area_le_of_horizontal_diameter hs.measurableSet (w := b-a) (m.entry_strip h) (by
    intro y x x' hx hx'
    have h₁ : x ∈ xs := ⟨(x,y), hx, rfl⟩
    have h₂ : x' ∈ xs := ⟨(x',y), hx', rfl⟩
    exact abs_le.mpr ⟨by linarith [ha.2 h₁, hb.2 h₂], by linarith [hb.2 h₁, ha.2 h₂]⟩)
  have h₀ := ha.2 hb.1
  have hd := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr h₀)).mp (large.trans hu)
  have hpos : 0 < b-a := lt_of_lt_of_le (by norm_num [screeningThreshold]) hd
  refine ⟨a, b-a, by simpa [xs] using he, hd, hw, ?_, ?_⟩
  · apply (le_div_iff₀ hpos).mpr
    linarith
  · apply (div_le_iff₀ hpos).mpr
    unfold screeningThreshold at hd
    linarith

end AmbidextrousSofa
