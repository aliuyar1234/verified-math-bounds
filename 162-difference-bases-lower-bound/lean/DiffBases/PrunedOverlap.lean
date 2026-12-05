import DiffBases.PrunedArc
import DiffBases.CliqueGeometry
import DiffBases.KernelRanges

open MeasureTheory Real Set Finset

namespace DiffBases

open KernelGrid KernelGrid.Data Certificate

private theorem overlap_properties : ∀ j : Fin 6, let p := (overlapAt j).1
    0 < p.normalization ∧ 0 ≤ p.curvature ∧ p.linearTerm=0 ∧
    p.modes.all (fun v ↦ v.term.valid) = true := by decide +kernel

/-- Subtract the window seed from the same translated overlap budget.
The positive part allows the seed credit to be zero. -/
theorem pruned_overlap_integral {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (j : Fin 6) (c : ℝ) {r ρ : ℝ} (hr : r ≤ 15/100) (hρ : ρ ≤ 15/1000) :
    let T := centeredCoordinate shortPeriod c
    let B := centeredArc shortPeriod c r
    let J := {x : ℝ | shortPeriod-1-ρ ≤ |T x|}
    let p := (overlapAt j).1
    (densityLaw f).real J + ∫ x in B, max 0 ((p.atZero:ℝ)-(p.curvature:ℝ)*(T x)^2) ∂densityLaw f ≤
      (p.upper lineU:ℝ) := by
  let L := shortPeriod
  let T := centeredCoordinate L c
  let B := centeredArc L c r
  let J := {x : ℝ | L-1-ρ ≤ |T x|}
  let p := (overlapAt j).1
  let credit (x : ℝ) := max 0 ((p.atZero:ℝ)-(p.curvature:ℝ)*(T x)^2)
  let φ (x : ℝ) := J.indicator (fun _ ↦ (1:ℝ)) x + B.indicator credit x
  have hL : 1398/1000 < L := by dsimp [L,shortPeriod]; linarith [trialPeriod.1]
  have hL' : L < 1402/1000 := by dsimp [L,shortPeriod]; linarith [trialPeriod.2]
  have hT := centeredCoordinate_measurable L c
  have hJ : MeasurableSet J := measurableSet_le measurable_const hT.norm
  have hB := centeredArc_measurable L c r
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  obtain ⟨hn,hK,hslope,hvalid⟩ := overlap_properties j
  have hK' : (0:ℝ) ≤ p.curvature := by exact_mod_cast hK
  have hI : Integrable credit μ := by
    refine (integrable_const (max 0 (p.atZero:ℝ))).mono' (by dsimp [credit,T]; fun_prop (disch:=exact hT)) ?_
    filter_upwards with x
    simp only [credit,Real.norm_eq_abs,abs_of_nonneg (le_max_left (0:ℝ) _)]
    exact max_le_max_left _ (sub_le_self _ (mul_nonneg hK' (sq_nonneg _)))
  have hφ : Integrable φ μ := ((integrable_const _).indicator hJ).add (hI.indicator hB)
  have heq : (∫ x, φ x ∂μ) = μ.real J + ∫ x in B, credit x ∂μ := by
    unfold φ
    rw [integral_add ((integrable_const (1:ℝ)).indicator hJ) (hI.indicator hB),integral_indicator hJ,
      integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one]
  change μ.real J+(∫ x in B, credit x ∂μ) ≤ _
  rw [← heq]
  have hp : overlapAt j ∈ overlapFamily := List.getElem_mem ..
  have hm := List.all_eq_true.mp (List.all_eq_true.mp all_line_spectral_modes.2 _ hp)
  apply pruned_polynomial_bound hf hint hnn hi hfloor hφ p hn (List.all_eq_true.mp hvalid) hm
  intro n x w hc
  obtain ⟨k,hk⟩ := clique_midpoint_lift hc (by linarith : 0 < L) c
  refine ⟨c+k*L,1,Or.inl rfl,?_⟩
  intro i hi
  rw [one_mul]
  let z := x i-(c+k*L)
  have hshort : |z| ≤ 1201/1000 := by linarith [hk i hi]
  have hpos := overlap_nonnegative j hshort
  by_cases hj : x i ∈ J
  · have hJ' : L-1-ρ ≤ |T (x i)| := hj
    have hnot : x i ∉ B := fun h ↦ by
      change |T (x i)| ≤ r at h
      linarith
    have band := overlap_lift_band hL hρ hshort hJ'
    simpa [φ,hj,hnot,z,p] using overlap_majorizes j band.1 band.2
  · by_cases hb : x i ∈ B
    · have hseed : |T (x i)| ≤ r := hb
      have hh := same_seed_coordinate (by linarith : 0 < L) hshort hseed (by linarith)
      have ht := p.quadratic_lower hn (List.all_eq_true.mp hvalid) z
      rw [show p.linearTerm=0 from hslope,Rat.cast_zero,zero_mul,add_zero] at ht
      change z = T (x i) at hh
      simp only [φ,indicator_of_notMem hj,zero_add,indicator_of_mem hb,credit]
      exact max_le hpos (hh ▸ ht)
    · simpa [φ,hj,hb,p,z] using hpos

end DiffBases
