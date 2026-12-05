import Grothendieck.SpectrumData.Equal21P0
import Grothendieck.SpectrumData.Equal21P1
import Grothendieck.SpectrumData.Equal21P2
import Grothendieck.SpectrumData.Equal21P3

namespace Grothendieck.Harmonic.Data

theorem energy21_correct (e : ℕ) (he : e<1220) :
    energy21[e]?.getD 0 = bankColumn banks21_raw e := by
  have h : Checks (fun e => energy21[e]?.getD 0 = bankColumn banks21_raw e) 0 1220 := (Checks.append columnEq21p0 (Checks.append columnEq21p1 (Checks.append columnEq21p2 columnEq21p3)))
  simpa only [Nat.zero_add] using h ⟨e,he⟩

noncomputable def columns21 : EnergyColumns physicalInput shifts21 610 :=
  banks21.columns energy21 energy21_correct

end Grothendieck.Harmonic.Data
