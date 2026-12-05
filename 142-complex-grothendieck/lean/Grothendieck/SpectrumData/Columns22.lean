import Grothendieck.SpectrumData.Equal22P0
import Grothendieck.SpectrumData.Equal22P1
import Grothendieck.SpectrumData.Equal22P2
import Grothendieck.SpectrumData.Equal22P3

namespace Grothendieck.Harmonic.Data

theorem energy22_correct (e : ℕ) (he : e<1220) :
    energy22[e]?.getD 0 = bankColumn banks22_raw e := by
  have h : Checks (fun e => energy22[e]?.getD 0 = bankColumn banks22_raw e) 0 1220 := (Checks.append columnEq22p0 (Checks.append columnEq22p1 (Checks.append columnEq22p2 columnEq22p3)))
  simpa only [Nat.zero_add] using h ⟨e,he⟩

noncomputable def columns22 : EnergyColumns physicalInput shifts22 610 :=
  banks22.columns energy22 energy22_correct

end Grothendieck.Harmonic.Data
