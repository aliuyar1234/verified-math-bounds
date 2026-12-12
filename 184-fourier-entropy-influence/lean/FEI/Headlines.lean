module

public import FEI.BiasedPivot
public import FEI.LocalLoss
public import FEI.Order
public import FEI.Relabel
public import FEI.SortedSelect
public import FEI.SliceProof
public import FEI.GapProof

/-! Assemble the fair and product estimates for arbitrary threshold gates.
All restrictions, including those with no free inputs, stay on the original
cube. Deterministic product laws are covered by continuity. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real
variable {a : Cube}

theorem Threshold.profile {f : Fn a} (hf : Threshold f) : GapProfile f := by
  obtain ⟨b,g,r,hs,hp,he⟩ := hf.sorted
  exact r.profile (f := f) (g := g) he (profile_of_slices (hs.reveals gap_inequality) hp)

theorem Threshold.drop {f : Fn a} (hf : Threshold f) : FairDrop f := by
  apply fair_drop_of_axis hf
  intro b g hg h
  obtain ⟨c,l,r,hs,_,he⟩ := hg.sorted
  have hr : r.Related g l := he
  rw [← r.influence hr,← r.variance hr] at h
  exact r.select hr (hs.select h)

theorem Threshold.fair_restrictions {f : Fn a} (hf : Threshold f) :
    FairRestrictions (15/2) f :=
  corrected_fair_of_drop hf.boolean (fun r => (hf.pinned r).profile) hf.drop

theorem regular_estimates {f : Fn a} (hf : Boolean f) :
    LocalEstimates f regularK regularGamma :=
  fun _ hq => ⟨flow_loss hf hq,regular_pivot hf hq⟩

theorem general_estimates {f : Fn a} (hf : Boolean f) (C : ℝ) :
    LocalEstimates f (generalK (max C (15/2))) generalGamma :=
  fun _ hq => ⟨flow_loss hf hq,general_pivot hf hq (le_max_right _ _)⟩

theorem threshold_bound : Single (@Threshold) (35/4) :=
  gates_from_local (fun hf => hf.profile) (fun hf => hf.drop)
    (fun hf => regular_estimates hf.boolean)

end FEI
