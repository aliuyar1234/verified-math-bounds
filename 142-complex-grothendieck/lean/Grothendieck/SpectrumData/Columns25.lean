import Grothendieck.SpectrumData.Equal25P0
import Grothendieck.SpectrumData.Equal25P1
import Grothendieck.SpectrumData.Equal25P2
import Grothendieck.SpectrumData.Equal25P3

namespace Grothendieck.Harmonic.Data

theorem energy25_correct (e : ℕ) (he : e<1220) :
    energy25[e]?.getD 0 = bankColumn banks25_raw e := by
  have h : Checks (fun e => energy25[e]?.getD 0 = bankColumn banks25_raw e) 0 1220 := (Checks.append columnEq25p0 (Checks.append columnEq25p1 (Checks.append columnEq25p2 columnEq25p3)))
  simpa only [Nat.zero_add] using h ⟨e,he⟩

noncomputable def columns25 : EnergyColumns physicalInput shifts25 610 :=
  banks25.columns energy25 energy25_correct

end Grothendieck.Harmonic.Data
