import Grothendieck.LayerCertificate

namespace Grothendieck.Harmonic

def fetchLayer (blocks : Array (Array ℤ)) (j : ℕ) : ℤ :=
  ((blocks[j/16]?.getD #[])[j%16]?).getD 0

theorem layerBlock_checks {c : CovNumbers} {cols : Array ℤ} {cut b size : ℕ}
    (block : LayerBlock c cols cut (16*b) size) (hs : size≤16) (chunks : Array (Array ℤ))
    (lookup : chunks[b]?.getD #[]=block.words) :
    Checks (fun j => fetchLayer chunks j=layerWord c cols cut j) (16*b) size := by
  intro i
  have hi := i.isLt
  have div : (16*b+i.val)/16=b := by omega
  have rem : (16*b+i.val)%16=i.val := by omega
  simp only [fetchLayer,div,rem,lookup,block.checked]

end Grothendieck.Harmonic
