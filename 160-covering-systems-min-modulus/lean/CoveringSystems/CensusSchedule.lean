import CoveringSystems.CensusShortfall
import CoveringSystems.BandWitness

namespace CoveringSystems.Census
open DivisorModel StrikeGrid

theorem finite_reset (N H : Nat) :
    R4.finiteStages N H=(R4.finiteStages N 0).map (Early.resetDepth H) := by
  unfold R4.finiteStages
  rw [List.map_filterMap]
  congr 1; funext p
  unfold Schedule.entry
  split <;> rfl

theorem scheduled_payment {p a amount : Nat} (large : 1<p) (cap : a≤5000)
    {sample : List PrimeStage} (same : R4.finiteStages (p-1) 0=sample)
    (value : (amount:Rat)≤paid sample p a) {H : Nat} (depth : 15≤H) :
    (amount:Rat)≤credit (R4.finiteStages (p-1) H) p a*(scale:Rat) := by
  have E := paid_sound (R4.finiteStages (p-1) H) large cap (by
    intro b hb
    obtain ⟨q,_,he⟩ := List.mem_filterMap.mp hb
    have d : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    rwa [d])
  rw [finite_reset (p-1) H,same,paid_reset] at E
  rw [finite_reset (p-1) H,same]
  exact Rat.le_trans value E

end CoveringSystems.Census
