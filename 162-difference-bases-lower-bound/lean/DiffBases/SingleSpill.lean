import DiffBases.SingleDomainFacts
import DiffBases.ProbeOuter

open Real Set MeasureTheory

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem square_upper (a : ℤ) : (decode a)^2 ≤ decode (mulUp a a) := by simpa [sq] using mulUp_sound a a
private theorem square_lower (a : ℤ) : decode (mul a a) ≤ (decode a)^2 := by simpa [sq] using mul_sound a a

theorem single_far_bound {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z) {i : Inputs}
    (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L)
    (hm : 0 ≤ m) (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    {ρ η e low : ℤ} (hρ : 0 < decode ρ) (hη : 1/1000 ≤ decode η) (hηsmall : decode η < 398/1000)
    (hsize : (decode ρ)^2+C.seed.variance ≤ (decode η)^2) (he : 0 < e)
    (hfactor : decode e ≤ C.seed.mass*(decode ρ)^2/(decode η)^2)
    (hdom : low ≤ η ∨ 0 < dist i (low-η)) (hlow : decode low ≤ 398/1000)
    (z : ℝ) (hz : decode low ≤ ‖(z:AddCircle L)‖) :
    let ν := (densityLaw f).map (centeredCoordinate L C.center)
    let win := if mulUp i.curvature (mulUp ρ ρ)<unit then i.upper else unit
    potential ν L (decode ρ) z ≤ decode (singleFar i win η e low) := by
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  let win := if mulUp i.curvature (mulUp ρ ρ)<unit then i.upper else unit
  obtain ⟨k,period⟩ := conf.frequency
  have P : potential ν L (decode ρ) z ≤ decode win := by
    unfold win; split_ifs with h
    · have hK : 0 ≤ decode i.curvature := by rw [scalar.curvature_eq]; norm_num [decode,unit]
      have H := ((mul_le_mul_of_nonneg_left (square_upper ρ) hK).trans (mulUp_sound _ _)).trans (monotone_d h.le)
      rw [scalar.curvature_eq,dunit] at H
      exact physical_peak_upper ν (centered_fourier_caps period C.fourier _) period hρ H z
    · rw [dunit]; exact potential_le_one ν
  change _ ≤ decode (if low ≤ η then win else min win (remoteRate i η e low))
  split_ifs with h
  · exact P
  · have hd := hdom.resolve_left h
    have H := far_potential hf hint hnn hi C.seed hm hρ (by linarith : 0 < decode η) (by linarith) (by linarith [conf.period_pos])
      hsize ((decoded_pos_iff _).mpr he) hfactor n conf.baseline ((decoded_pos_iff _).mpr hd) floor hδ hz
      (Filter.Eventually.of_forall (fun (x : ℝ) hx hdist ↦ conf.integer_cost scalar.angle_eq (by omega)
        (by rw [fixed_sub]; linarith) x (by rwa [fixed_sub]) hx (Or.inr (Or.inl (by rw [fixed_sub]; linarith)))))
    have H' := remote_rate_sound i η e low (by rw [scalar.periodFactor]; positivity)
      ((decoded_nonneg_iff _).mp (by linarith)) he scalar.floor_le hd
    rw [scalar.periodFactor,Int.cast_natCast] at H'
    rw [monotone_d.map_min]; exact le_min P (H.trans H')

theorem transition_height_sound {s u ρ : ℤ} (hρ : 0 < decode ρ) :
    1-(max 0 (decode s-decode u))^2/(decode ρ)^2 ≤ decode (transitionHeight s u ρ) := by
  let g := max 0 (s-u)
  have he : decode g=max 0 (decode s-decode u) := by rw [show decode g= _ from monotone_d.map_max,fixed_sub]; norm_num [decode]
  have H := div_sound (mul g g) (mulUp ρ ρ) ((decoded_pos_iff _).mp ((sq_pos_of_pos hρ).trans_le (square_upper ρ)))
  have G := H.trans ((div_le_div_of_nonneg_right (square_lower g) ((sq_nonneg _).trans (square_upper ρ))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hρ) (square_upper ρ)))
  rw [he] at G
  unfold transitionHeight; rw [fixed_sub,dunit]; exact sub_le_sub_left G _

theorem transition_numeric {μ : Measure ℝ} [IsProbabilityMeasure μ] {i : Inputs} {L : ℝ}
    (C : Candidate i μ L) (bounds : ArcCosts i μ L) {s r u ρ a : ℤ}
    (hρ : 0 < decode ρ) (hrs : r ≤ s) (hu : decode s-decode ρ ≤ decode u)
    (domρ : arcDomain i ρ=true) (domU : arcDomain i (u+ρ)=true)
    (hmass : decode a ≤ (μ.map (centeredCoordinate L C.center)).real (circleBall L 0 (decode r)))
    (z : ℝ) (hz : ‖(z:AddCircle L)‖ ≤ decode u) :
    let ν := μ.map (centeredCoordinate L C.center)
    (∫ y in (circleBall L 0 (decode s))ᶜ, circleWindow L (decode ρ) (y:AddCircle L) z ∂ν) ≤
      decode (mulUp (transitionHeight s u ρ) (min (arc i ρ) (max 0 (arc i (u+ρ)-a)))) := by
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  let M := ν.real (circleBall L (z:AddCircle L) (decode ρ))
  let N := ν.real (circleBall L 0 (decode u+decode ρ))
  have Mbound : M ≤ decode (arc i ρ) := C.projected_arc bounds _ domρ
  have Nbound := C.projected_arc bounds 0 domU
  have add : decode (u+ρ)=decode u+decode ρ := by unfold decode; push_cast; ring
  rw [add] at Nbound
  have H := transition_spill ν hρ (monotone_d hrs) hz hu hmass
  let h := 1-(max 0 (decode s-decode u))^2/(decode ρ)^2
  have hh : 0 ≤ h := by
    have H := pow_le_pow_left₀ (le_max_left 0 _) (max_le hρ.le (by linarith : decode s-decode u ≤ decode ρ)) 2
    exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hρ)).mpr H)
  have hN0 : decode a ≤ N := hmass.trans (measureReal_mono (fun x hx ↦ circleBall_zero_iff.mpr
    ((circleBall_zero_iff.mp hx).trans (by linarith [monotone_d hrs]))))
  have cap : min M (N-decode a) ≤ decode (min (arc i ρ) (max 0 (arc i (u+ρ)-a))) := by
    rw [monotone_d.map_min,monotone_d.map_max,fixed_sub]
    exact min_le_min Mbound ((sub_le_sub_right Nbound _).trans (le_max_right _ _))
  have hU := mul_le_mul (transition_height_sound (s:=s) (u:=u) hρ) cap (le_min measureReal_nonneg (sub_nonneg.mpr hN0))
    (hh.trans (transition_height_sound hρ))
  exact H.trans (hU.trans (mulUp_sound _ _))

end DiffBases.Certificate
