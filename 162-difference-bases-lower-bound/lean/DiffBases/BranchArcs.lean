import DiffBases.PhysicalArc
import DiffBases.PhysicalConcentric
import DiffBases.ProjectedCaps
import DiffBases.ProjectedSupport

open MeasureTheory Set Real

namespace DiffBases.Certificate

private def branchSigns (i : Inputs) : Bool :=
  0 ≤ i.upper && 0 ≤ i.extra && i.localCaps.all (fun q ↦ 0 ≤ q.curve)

private theorem signs_line : lineBranches.all (fun b ↦ branchSigns b.1)=true := by decide +kernel
private theorem signs_diameter : diameterBranches.all (fun b ↦ branchSigns b.1)=true := by decide +kernel

theorem arc_nonneg {i : Inputs} (hU : 0 ≤ i.upper) (hE : 0 ≤ i.extra) (s : ℤ) : 0 ≤ arc i s := by
  have cap (u k v : ℤ) (hu : 0 ≤ u) : 0 ≤ massCap u k v := by
    unfold massCap sqrtUp; exact Int.ediv_nonneg (by positivity) (by decide)
  have fold (ks : List Cap) (a : ℤ) (ha : 0 ≤ a) : 0 ≤ ks.foldl
      (fun z k ↦ max z (massCap k.upper k.curve (moment i s))) a := by
    induction ks generalizing a with
    | nil => exact ha
    | cons h t ih => exact ih _ (ha.trans (le_max_left _ _))
  have base := le_min (by decide : 0 ≤ unit) (le_min (cap i.upper i.curvature (moment i s) hU) (cap i.extra i.extraCurve (moment i s) hE))
  unfold arc
  split_ifs
  · exact (by decide : 0 ≤ unit)
  · exact base
  · exact le_min base (fold _ _ le_rfl)

structure ArcCosts (i : Inputs) (μ : Measure ℝ) (L : ℝ) : Prop where
  arc : ∀ c s, arcDomain i s=true → μ.real (centeredArc L c (decode s)) ≤ decode (Certificate.arc i s)
  cost : ∀ c s, ∀ q ∈ CandidateKernels i s, 0 ≤ q.curve ∧
    μ.real (centeredArc L c (decode s)) - decode q.curve*(∫ x in centeredArc L c (decode s), (centeredCoordinate L c x)^2 ∂μ) ≤ decode q.upper

private theorem to_small {s : ℤ} (h : s ≤ 15*unit/100) : decode s ≤ 15/100 := by
  norm_num [unit] at h
  have H : (s:ℝ) ≤ 15000000000000 := by exact_mod_cast h
  unfold decode unit; linarith

private theorem harmonic_costs (μ : Measure ℝ) [IsFiniteMeasure μ] {i : Inputs} {L : ℝ} {k : ℤ}
    (hL : 0 < L) (hp : trialFrequency*L=k*(2*π)) (F : FourierCaps μ i)
    (hk : i.curvature=3509148623108410) (he : i.extraCurve=4136821135643092)
    (c : ℝ) (s : ℤ) (q : Cap) (hq : q ∈ [⟨i.upper,i.curvature⟩,⟨i.extra,i.extraCurve⟩]) :
    0 ≤ q.curve ∧ μ.real (centeredArc L c (decode s)) - decode q.curve*
      (∫ x in centeredArc L c (decode s), (centeredCoordinate L c x)^2 ∂μ) ≤ decode q.upper := by
  have H := harmonic_arc_estimates i μ F hL hp hk he c (decode s) 0
  simp only [sub_zero] at H
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨by dsimp; omega,H.1⟩
  · exact ⟨by dsimp; omega,H.2⟩

theorem line_arc_costs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f z)
    (j : Fin 50) (hs : ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f (4000000/9737931) z) ≤ decode (lineEntry j).1.deficit)
    (F : FourierCaps (densityLaw f) (lineEntry j).1) : ArcCosts (lineEntry j).1 (densityLaw f) shortPeriod := by
  let i := (lineEntry j).1
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have H := List.all_eq_true.mp signs_line _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  change branchSigns i=true at H
  simp only [branchSigns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  have hL : 1398/1000 ≤ shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
  have hp : trialFrequency*shortPeriod=(1:ℤ)*(2*π) := by unfold shortPeriod; field_simp [trialFrequency_pos.ne']; norm_num
  constructor
  · intro c s hD
    apply physical_arc_bound hf hint hnn hi (by norm_num) floor hp hL hs.angle_eq hs.floor_le hδ F hs.curvature_eq hs.extraCurve_eq hD c _ (arc_nonneg H.1.1 H.1.2 s)
    intro b hb _ _ ht hn
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨q,hq,H.2 q hq,line_local_law hf hint hnn hi floor j q hq ht hb⟩
  · intro c s q hq
    rcases List.mem_append.mp hq with ha | hb
    · exact harmonic_costs μ (by linarith : 0 < shortPeriod) hp F hs.curvature_eq hs.extraCurve_eq _ _ _ ha
    · change q ∈ (if i.factor==2 && s ≤ 15*unit/100 then i.localCaps else []) at hb
      split_ifs at hb with hh
      · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
        have ht := to_small hh.2
        by_cases nonneg : 0 ≤ decode s
        · exact ⟨H.2 q hb,by simpa only [sub_zero] using line_local_law hf hint hnn hi floor j q hb (c:=c) ht (show |(0:ℝ)| ≤ decode s by simpa using nonneg)⟩
        · have empty : centeredArc shortPeriod c (decode s)=∅ := eq_empty_iff_forall_notMem.mpr
            (fun x hx ↦ nonneg ((abs_nonneg _).trans hx))
          have hqU := ((line_pruned_enclosure j).2 _ hb).integral
          have nonnegU : 0 ≤ (KernelGrid.Data.pruned.upper lineU:ℝ) := by exact_mod_cast (show 0 ≤ KernelGrid.Data.pruned.upper lineU by decide +kernel)
          exact ⟨H.2 q hb,by simpa [empty] using nonnegU.trans hqU⟩
      · simp at hb

theorem diameter_arc_costs {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) (support : Function.support f ⊆ Icc (0:ℝ) (1001/1000))
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f z)
    (j : Fin 50) (hs : ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000))
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f (10000/24347) z) ≤ decode (diameterEntry j).1.deficit)
    (F : FourierCaps (densityLaw f) (diameterEntry j).1) : ArcCosts (diameterEntry j).1 (densityLaw f) (2*shortPeriod) := by
  let i := (diameterEntry j).1
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have H := List.all_eq_true.mp signs_diameter _ (List.getElem_mem (l:=diameterBranches) (n:=j.val) (diameter_metadata.1.symm ▸ j.isLt))
  change branchSigns i=true at H
  simp only [branchSigns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  have hL : 1398/1000 ≤ 2*shortPeriod := by unfold shortPeriod; linarith [trialPeriod.1]
  have hp : trialFrequency*(2*shortPeriod)=(2:ℤ)*(2*π) := by unfold shortPeriod; field_simp [trialFrequency_pos.ne']; ring
  constructor
  · intro c s hD
    apply physical_arc_bound hf hint hnn hi (by norm_num) floor hp hL hs.angle_eq hs.floor_le hδ F hs.curvature_eq hs.extraCurve_eq hD c _ (arc_nonneg H.1.1 H.1.2 s)
    intro b _ hmean hpos ht _
    obtain ⟨q,hq,h⟩ := diameter_local_law hf hint hnn hi support floor j hz ht hpos hmean
    exact ⟨q,hq,H.2 _ hq,h⟩
  · intro c s q hq
    simp only [CandidateKernels,hs.periodFactor,show ((1:ℤ)==2)=false by decide,Bool.false_and] at hq
    exact harmonic_costs μ (by linarith : 0 < 2*shortPeriod) hp F hs.curvature_eq hs.extraCurve_eq _ _ _ hq

end DiffBases.Certificate
