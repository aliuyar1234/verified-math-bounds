import CoveringSystems.SavingPackedMixture
import CoveringSystems.SavingNearCells

namespace CoveringSystems.SavingLedger.ProfileCell
open DivisorModel RoughStage Census.Summary PackedLanes

structure Packed where
  gain : Nat
  response : Nat

def Packed.cell (x : Packed) : Cell := ⟨x.gain,fun i j => lane x.response (3*i+j)⟩

def natGain (p a h k rank : Nat) (low high : Nat → Nat) (child : Nat → Cell) :=
  let first:=13224/p;let second:=13224/p^2
  if missing p (low first) (low second)≤h*p^2 then
    let c:=scaledRates p a ⟨word p h (high first) (high second),W⟩ (pool p h (low first) (low second))
    step Core.D c (child 0).gain (positives p (fun e => (child e).gain) 0 k) (replyWord p ((child 0).jet rank))
  else 0

theorem natGain_sound {p a h k rank : Nat} (prime : 1<p) (cap : a≤5000) (low high : Nat → Nat) (child : Nat → Cell) :
    natGain p a h k rank low high child≤gainCost p a h k rank low high child := by
  unfold natGain; dsimp only; split
  · rename_i ok
    have E:=scaledRates_eq prime cap (Fraction.division_rep (word p h (high (13224/p)) (high (13224/p^2))) W (by decide))
      (pool_rep prime ok)
    rw [E]; exact Nat.le_refl _
  · exact Nat.zero_le _

def atomTerms (p a k : Nat) (child : Nat → Packed) := (List.range k).map (fun e => (FixedLaw.probability p a e,(child e).response))

theorem atoms_at (p a k : Nat) (child : Nat → Packed) (i j : Nat) :
    totalLane (atomTerms p a k child) (3*i+j)/S=FixedLaw.lower p a k (fun e => (child e).cell.jet i j) := by
  unfold totalLane atomTerms FixedLaw.lower; simp only [List.map_map]; rfl

def checkSource (p a h width : Nat) (labels high : Nat → Nat) (src : Nat) := rangeOK (fun i =>
  rangeOK (fun j => decide (lane src (3*i+j)≤inc p a h (labels i) high j)) 0 3) 0 width

theorem packed_jets {p a h k width src : Nat} {labels high : Nat → Nat} {child : Nat → Packed} {new : Packed}
    (localProof : checkSource p a h width labels high src=true)
    (proof : checkMixture (3*width) src new.response (atomTerms p a k child)=true) (i : Nat) (idx : i<width) (j : Nat) (layer : j<3) :
    new.cell.jet i j≤jetCost p a h k labels high (fun e => (child e).cell) i j := by
  have L:=of_decide_eq_true (each (each localProof i idx) j layer)
  have M:=mixture_sound proof (3*i+j) (by omega)
  rw [atoms_at] at M; exact Nat.le_trans M (Nat.add_le_add_right L _)

/-- Later virtual primes may reuse the last proved increment of a shorter row. -/
def repeatLast (n : Nat) (row : Cell) : Cell := ⟨row.gain,fun i j => row.jet (min i (n-1)) j⟩

theorem repeat_valid {labels : Nat → Nat} {n full : Nat} {bs ds row} (known : Valid labels n bs ds row) (positive : 0<n)
    (mono : ∀ i j,i≤j → j<full → labels i≤labels j) : Valid labels full bs ds (repeatLast n row) := by
  refine ⟨known.1,?_⟩; intro i idx j layer
  have low:=Nat.min_le_left i (n-1)
  have H:=known.2 (min i (n-1)) (by have := Nat.min_le_right i (n-1); omega) j layer
  exact Rat.le_trans H (Rat.mul_le_mul_of_nonneg_left (virtual_delta 13225 (mono _ _ low idx) j bs ds) Rat.natCast_nonneg)

end CoveringSystems.SavingLedger.ProfileCell
