import AmbidextrousSofa.Barrier

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory

/-- Two infinite unit strips. The second normal (a,b) is a unit vector
when the sloping strip has Euclidean width one. -/
def stripPair (y₀ a b d : ℝ) : Set Plane :=
  {p | y₀ ≤ p.2 ∧ p.2 ≤ y₀+1 ∧ d ≤ a*p.1+b*p.2 ∧ a*p.1+b*p.2 ≤ d+1}

theorem stripPair_measurable (y₀ a b d : ℝ) : MeasurableSet (stripPair y₀ a b d) := by
  apply IsClosed.measurableSet
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop : Continuous (fun p : Plane => a*p.1+b*p.2))).inter
      (isClosed_le (by fun_prop : Continuous (fun p : Plane => a*p.1+b*p.2)) continuous_const)))

theorem stripPair_area_pos (y₀ a b d : ℝ) (ha : 0 < a) :
    volume (stripPair y₀ a b d) = ENNReal.ofReal (1/a) := by
  classical
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (stripPair_measurable ..)]
  suffices hh : (fun y : ℝ => volume ((fun x : ℝ => (x,y)) ⁻¹' stripPair y₀ a b d)) =
      (Icc y₀ (y₀+1)).indicator (fun _ => ENNReal.ofReal (1/a)) by
    rw [hh]
    simp [measurableSet_Icc]
  funext y
  by_cases hy : y ∈ Icc y₀ (y₀+1)
  · rw [indicator_of_mem hy]
    have he : (fun x : ℝ => (x,y)) ⁻¹' stripPair y₀ a b d =
        Icc ((d-b*y)/a) ((d+1-b*y)/a) := by
      ext x
      change (_ ∧ _ ∧ _ ∧ _) ↔ _ ≤ x ∧ x ≤ _
      rw [div_le_iff₀ ha, le_div_iff₀ ha]
      constructor
      · rintro ⟨_, _, h₁, h₂⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨hy.1, hy.2, by linarith, by linarith⟩
    rw [he, Real.volume_Icc]
    congr 1
    ring
  · rw [indicator_of_notMem hy]
    have he : (fun x : ℝ => (x,y)) ⁻¹' stripPair y₀ a b d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨hx.1, hx.2.1⟩
    simp [he]

theorem stripPair_area (y₀ a b d : ℝ) (ha : a ≠ 0) :
    volume (stripPair y₀ a b d) = ENNReal.ofReal (1/|a|) := by
  rcases ha.lt_or_gt with h | h
  · have he : stripPair y₀ a b d = stripPair y₀ (-a) (-b) (-d-1) := by
      ext p
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
      constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₁, h₂, by linarith, by linarith⟩
    rw [he, stripPair_area_pos _ _ _ _ (by linarith), abs_of_neg h]
  · rw [stripPair_area_pos _ _ _ _ h, abs_of_pos h]

theorem stripPair_slope_bound {s : Set Plane} {T y₀ a b d : ℝ}
    (large : ENNReal.ofReal T ≤ volume s)
    (hs : s ⊆ stripPair y₀ a b d) : T*|a| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · have h := large.trans (measure_mono hs)
    rw [stripPair_area _ _ _ _ ha] at h
    exact (le_div_iff₀ (abs_pos.mpr ha)).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h)

theorem Motion.middle_slope {m : Motion} {s : Set Plane} {g T : ℝ}
    (h : AdmitsMotion s g m) (large : ENNReal.ofReal T ≤ volume s)
    {t : I} (ht : t ∈ m.Times s middleStrip) : T * |Real.cos (m.angle t)| ≤ 1 := by
  apply stripPair_slope_bound (y₀ := -(m.shift 0).2) (b := -Real.sin (m.angle t))
    (d := -(m.shift t).1) large
  intro p hp
  have he := m.entry_strip h p hp
  have hh := ht p hp
  change 0 ≤ (m.atTime t p).1 ∧ (m.atTime t p).1 ≤ 1 at hh
  simp only [atTime, place] at hh
  exact ⟨he.1, he.2, by linarith [hh.1], by linarith [hh.2]⟩

theorem Motion.exit_slope {m : Motion} {s : Set Plane} {g T : ℝ}
    (h : AdmitsMotion s g m) (large : ENNReal.ofReal T ≤ volume s) :
    T * |Real.sin (m.angle 1)| ≤ 1 := by
  apply stripPair_slope_bound (y₀ := -(m.shift 0).2) (b := Real.cos (m.angle 1))
    (d := g-(m.shift 1).2) large
  intro p hp
  have he := m.entry_strip h p hp
  have hh := (h.exits p hp).2
  change g ≤ (m.atTime 1 p).2 ∧ (m.atTime 1 p).2 ≤ g+1 at hh
  simp only [atTime, place] at hh
  exact ⟨he.1, he.2, by linarith [hh.1], by linarith [hh.2]⟩

end AmbidextrousSofa
