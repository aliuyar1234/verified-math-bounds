import AmbidextrousSofa.Individuals
import AmbidextrousSofa.CoreWitness

namespace AmbidextrousSofa
open MeasureTheory Set

theorem from_core_witness_exclusion (excluded : ∀ (ps : List PoseSupport) (z : ℝ), ¬ Radix.CoreWitness ps z) {S : Set (ℝ × ℝ)} (compact : IsCompact S)
    (connected : IsConnected S) {gap : ℝ} {motion : Motion}
    (moving : AdmitsMotion S gap motion) :
    MeasureTheory.volume S ≤ ENNReal.ofReal (413 / 250 : ℝ) := by
  by_contra! h
  have large : ENNReal.ofReal screeningThreshold ≤ volume S :=
    (ENNReal.ofReal_le_ofReal (by norm_num [screeningThreshold] : screeningThreshold≤(413/250:ℝ))).trans h.le
  obtain ⟨m,e,s,z,_,b⟩ := Motion.to_case_body compact connected moving large
  obtain ⟨hm,he⟩ := individual_orientation_cases b compact large
  have scaled := Slices.FinitePoses.scaled_lower b.toFinitePoses compact (by norm_num : (0:ℝ)≤413/250) h.le
  obtain ⟨_,_,w⟩ := Radix.physical_core_witness b hm he scaled
  exact excluded _ _ w

end AmbidextrousSofa
