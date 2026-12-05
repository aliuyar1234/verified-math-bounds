import Grothendieck.SpectrumData.Equal26P0
import Grothendieck.SpectrumData.Equal26P1
import Grothendieck.SpectrumData.Equal26P2
import Grothendieck.SpectrumData.Equal26P3

namespace Grothendieck.Harmonic.Data

theorem energy26_correct (e : ℕ) (he : e<1220) :
    energy26[e]?.getD 0 = bankColumn banks26_raw e := by
  have h : Checks (fun e => energy26[e]?.getD 0 = bankColumn banks26_raw e) 0 1220 := (Checks.append columnEq26p0 (Checks.append columnEq26p1 (Checks.append columnEq26p2 columnEq26p3)))
  simpa only [Nat.zero_add] using h ⟨e,he⟩

noncomputable def columns26 : EnergyColumns physicalInput shifts26 610 :=
  banks26.columns energy26 energy26_correct

end Grothendieck.Harmonic.Data
