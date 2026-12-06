import CoveringSystems.SavingPrimeGain
import CoveringSystems.SavingBandCertificate

namespace CoveringSystems.SavingLedger.Broad
open DivisorModel PrimeStage RoughStage FarBand Census.Summary

def ValidJets (g : Grid) (bs : List PrimeStage) (next j : Nat) (v : Nat → Nat) :=
  ∀ i,i≤g.size → ∀ r,29≤r → ∀ ds,Regular next ds → g.low i≤ds.length →
    (v i:Rat)*(ds.length:Rat)≤(W:Rat)*delta 13225 r j bs ds*(g.low i:Rat)

def ValidGains (g : Grid) (bs : List PrimeStage) (next : Nat) (v : Nat → Nat) :=
  ∀ i ds,g.Interval i ds.length → Regular next ds → (v i:Rat)≤(W:Rat)*saving 13225 bs ds

def Valid (g : Grid) (bs : List PrimeStage) (next : Nat) (row : Columns) :=
  ValidGains g bs next row.gains ∧ ∀ j,j<3 → ValidJets g bs next j (row.jet j)

private theorem round_le (x : Nat) : ((x/1024:Nat):Rat)*1024≤(x:Rat) := by
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self x 1024)

def fromFar (v : Columns) : Columns := ⟨fun j i => v.jet j i/1024,fun i => v.gains i/1024⟩

theorem far_origin {g : Grid} {bs v} (far : FarBand.Valid g bs v) (next : Nat)
    (wide : ∀ b∈bs,13225≤b.prime ∧ 1≤b.depth) : Valid g bs next (fromFar v) := by
  have scale : (probScale:Rat)=(W:Rat)*1024 := by decide +kernel
  have norm (i : Nat) : scaled i*(probScale:Rat)=(i:Rat) := Rat.div_mul_cancel (by decide : (probScale:Rat)≠0)
  constructor
  · intro i ds h R
    have H:=Rat.mul_le_mul_of_nonneg_right (far.1 i ds h R.positive) (Rat.natCast_nonneg (a:=probScale))
    rw [norm,scale] at H
    have Q:=Rat.le_trans (round_le _) H
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<1024)
    change ((v.gains i/1024:Nat):Rat)*1024≤_; grind only
  · intro j hj i idx r rp ds R low
    let x:=List.replicate (g.low i) 1
    have len : x.length=g.low i := List.length_replicate ..
    have px : ∀ d∈x,0<d := by intro d hd; obtain rfl : d=1 := (List.mem_replicate.mp hd).2; decide
    have A:=Rat.mul_le_mul_of_nonneg_right (far.2 j hj i idx r (by omega) x len px) (Rat.natCast_nonneg (a:=ds.length))
    have L:=far_increment_scale (j:=j) (r:=r) (by omega) bs wide x ds px R.positive (len ▸ low)
    rw [len] at L
    have H:=Rat.mul_le_mul_of_nonneg_right (Rat.le_trans A L) (Rat.natCast_nonneg (a:=probScale))
    have eq (a b k : Rat) : a*b*k=a*k*b := by grind only
    rw [eq,norm,scale] at H
    have P:=Rat.mul_le_mul_of_nonneg_right (round_le (v.jet j i)) (Rat.natCast_nonneg (a:=ds.length))
    have T:=Rat.le_trans P H
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<1024)
    change ((v.jet j i/1024:Nat):Rat)*(ds.length:Rat)*1024≤_; grind only

theorem gain_lookup {g : Grid} {bs p v} (valid : ValidGains g bs p v) (ds : List Nat) (R : Regular p ds) :
    (g.gain v ds.length:Rat)≤(W:Rat)*saving 13225 bs ds := by
  dsimp only [Grid.gain]; split
  · exact valid _ ds (by assumption) R
  · exact Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (saving_nonneg ..)

theorem jet_at {g : Grid} {bs p j v} (valid : ValidJets g bs p j v) (r : Nat) (rp : 29≤r)
    (ds : List Nat) (R : Regular p ds) {i : Nat} (idx : i≤g.size) (pos : 0<g.low i) (lo : g.low i≤ds.length) :
    (v i:Rat)≤(W:Rat)*delta 13225 r j bs ds := by
  have H:=valid i idx r rp ds R lo
  have C:=Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr lo) (Rat.natCast_nonneg (a:=v i))
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans C H) (Rat.natCast_pos.mpr pos)

theorem jet_lookup {g : Grid} {bs p j v} (valid : ValidJets g bs p j v) {r : Nat} (rp : 29≤r) (ds : List Nat)
    (R : Regular p ds) {l h d : Nat} (low : l≤h) (height : ds.length=h*d) :
    (g.jet v (l*d):Rat)*(h:Rat)≤(W:Rat)*delta 13225 r j bs ds*(l:Rat) := by
  dsimp only [Grid.jet]; split
  · rename_i test; obtain ⟨idx,pos,le⟩:=test
    let i:=g.place (l*d)
    have C:=valid i idx r rp ds R (height ▸ Nat.le_trans le (Nat.mul_le_mul_right d low))
    rw [height,Rat.natCast_mul] at C
    have Q:=Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (v i*(l*d)) (g.low i))
    simp only [Rat.natCast_mul] at Q
    have T:=Rat.mul_le_mul_of_nonneg_right Q (Rat.natCast_nonneg (a:=h))
    have M:=Rat.mul_le_mul_of_nonneg_right C (Rat.natCast_nonneg (a:=l))
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pos)
    change ((v i*(l*d)/g.low i:Nat):Rat)*(h:Rat)*(g.low i:Rat)≤_
    change ((v i*(l*d)/g.low i:Nat):Rat)*(g.low i:Rat)*(h:Rat)≤_ at T
    grind only
  · change 0*(h:Rat)≤_; rw [Rat.zero_mul]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (delta_nonneg ..)) Rat.natCast_nonneg

end CoveringSystems.SavingLedger.Broad
