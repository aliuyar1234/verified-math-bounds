import AmbidextrousSofa.OrientationCases
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory Real Schedule

noncomputable def normalsMap (a b c d : ℝ) : Plane →ₗ[ℝ] Plane :=
  ((a • LinearMap.fst ℝ ℝ ℝ) + (b • LinearMap.snd ℝ ℝ ℝ)).prod
    ((c • LinearMap.fst ℝ ℝ ℝ) + (d • LinearMap.snd ℝ ℝ ℝ))

theorem normals_det (a b c d : ℝ) :
    LinearMap.det (normalsMap a b c d) = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, normalsMap, Module.Basis.coe_finTwoProd_repr]

theorem two_strips_bound {s : Set Plane} {a b c d L R T : ℝ}
    (hs : ∀ p ∈ s, a*p.1+b*p.2 ∈ Icc L (L+1) ∧ c*p.1+d*p.2 ∈ Icc R (R+1))
    (large : ENNReal.ofReal T ≤ volume s) : T*|a*d-b*c| ≤ 1 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  by_cases h : a*d-b*c = 0
  · simp [h]
  let box := (Icc L (L+1)) ×ˢ (Icc R (R+1))
  have hi : s ⊆ normalsMap a b c d ⁻¹' box := fun p hp => hs p hp
  have hh := large.trans (measure_mono hi)
  have hd : (normalsMap a b c d).det ≠ 0 := by rwa [normals_det]
  rw [Measure.addHaar_preimage_linearMap volume hd, normals_det, abs_inv] at hh
  have hu : volume box = 1 := by
    dsimp only [box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp
  rw [hu, mul_one] at hh
  have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  exact (le_div_iff₀ (abs_pos.mpr h)).mp (by simpa only [one_div] using hv)

theorem Motion.cross_slope {m : Motion} {s : Set Plane} {g T : ℝ}
    (h : AdmitsMotion s g m) (large : ENNReal.ofReal T ≤ volume s)
    {t : I} (ht : t ∈ m.Times s middleStrip) :
    T*|cos (m.angle t - m.angle 1)| ≤ 1 := by
  have hrows (p : Plane) (hp : p ∈ s) :
      cos (m.angle t)*p.1+(-sin (m.angle t))*p.2 ∈ Icc (-(m.shift t).1) (-(m.shift t).1+1) ∧
      sin (m.angle 1)*p.1+cos (m.angle 1)*p.2 ∈ Icc (g-(m.shift 1).2) (g-(m.shift 1).2+1) := by
    have hm := ht p hp
    have he := (h.exits p hp).2
    change 0 ≤ (m.atTime t p).1 ∧ (m.atTime t p).1 ≤ 1 at hm
    change g ≤ (m.atTime 1 p).2 ∧ (m.atTime 1 p).2 ≤ g+1 at he
    simp only [atTime, place] at hm he
    exact ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ⟨by linarith [he.1], by linarith [he.2]⟩⟩
  have hh := two_strips_bound hrows large
  simpa [cos_sub, mul_comm (sin (m.angle 1))] using hh

/-- An arithmetic test on two *earlier* cut indices. -/
def separatedNormals (i j : Fin 8) : Prop :=
  (1 : ℚ) < (16499/10000 : ℚ)*(si (cut i)*co (cut j)+co (cut i)*si (cut j))

instance (i j : Fin 8) : Decidable (separatedNormals i j) :=
  inferInstanceAs (Decidable ((_ : ℚ) < _))

theorem Motion.excludes_separated_normals {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (large : ENNReal.ofReal screeningThreshold ≤ volume s)
    {mid exit : Fin 8} {u v : I} (hc : OrientationCase m s g mid exit u v)
    {i j : Fin 8} (hi : i < mid) (hj : j < exit) : ¬ separatedNormals i j := by
  intro hn
  have limit (i : Fin 8) : Schedule.angle (cut i) ≤ π/4 := by
    have hall : ∀ k : Fin 8, cut k ≤ 17 := by decide +kernel
    exact (angle_mono (hall i)).trans angle17_le_quarter
  let t := if m.angle u ≤ m.angle v then u else v
  have hm : t ∈ m.Times s middleStrip := by dsimp [t]; split <;> first | exact hc.mid₁ | exact hc.mid₂
  have hθ : m.angle t = min (m.angle u) (m.angle v) := by
    dsimp [t]
    split <;> rename_i hh
    · exact (min_eq_left hh).symm
    · exact (min_eq_right (le_of_not_ge hh)).symm
  have hd₀ : 0 ≤ m.angle t-m.angle 1 := by
    rw [hθ]
    linarith [hc.middle_lower, hc.exit_upper, limit mid, limit exit]
  have hd₁ : m.angle t-m.angle 1 ≤ π/2-(Schedule.angle (cut i)+Schedule.angle (cut j)) := by
    rw [hθ]
    linarith [hc.middle_earlier i hi, hc.exit_earlier j hj]
  have hπ : π/2-(Schedule.angle (cut i)+Schedule.angle (cut j)) ≤ π := by
    linarith [pi_pos, (angle_range (cut i)).1, (angle_range (cut j)).1]
  have hcos := strictAntiOn_cos.antitoneOn (show m.angle t-m.angle 1 ∈ Icc 0 π from
    ⟨hd₀, hd₁.trans hπ⟩) (show _ ∈ Icc 0 π from ⟨hd₀.trans hd₁,hπ⟩) hd₁
  rw [cos_pi_div_two_sub,sin_add,angle_cos,angle_sin,angle_cos,angle_sin] at hcos
  have hnum : 1 < screeningThreshold * ((si (cut i) : ℝ)*co (cut j)+co (cut i)*si (cut j)) := by
    unfold separatedNormals at hn
    unfold screeningThreshold
    have hh := (Rat.cast_lt (K := ℝ)).mpr hn
    push_cast at hh
    exact hh
  have hp := mul_le_mul_of_nonneg_left (hcos.trans (le_abs_self _))
    (by norm_num [screeningThreshold] : 0 ≤ screeningThreshold)
  linarith only [m.cross_slope h large hm,hnum,hp]

def excludedPair (p : Fin 8 × Fin 8) : Bool :=
  if hi : 0 < p.1.val then if hj : 0 < p.2.val then
    decide (separatedNormals ⟨p.1.val-1, by omega⟩ ⟨p.2.val-1, by omega⟩)
  else false else false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem excludedPair_count :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p => excludedPair p)).card = 37 := by
  decide +kernel

theorem Motion.case_survives {m : Motion} {s : Set Plane} {g : ℝ}
    (h : AdmitsMotion s g m) (large : ENNReal.ofReal screeningThreshold ≤ volume s)
    {mid exit : Fin 8} {u v : I} (hc : OrientationCase m s g mid exit u v) :
    excludedPair (mid,exit) = false := by
  unfold excludedPair
  dsimp only
  split
  · split
    · apply decide_eq_false
      exact m.excludes_separated_normals h large hc (by change mid.val-1 < mid.val; omega)
        (by change exit.val-1 < exit.val; omega)
    · rfl
  · rfl

end AmbidextrousSofa
