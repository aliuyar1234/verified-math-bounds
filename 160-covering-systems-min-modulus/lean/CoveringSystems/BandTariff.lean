import CoveringSystems.BandEndpoint
import CoveringSystems.BandRanks

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel HeightAtoms

theorem raw_chord (pre : List PrimeStage) {lo p hi a : Nat} (large : 1<lo) (low : lo≤p) (high : p≤hi) (cap : a≤5000) :
    raw pre p a*((hi-lo:Nat):Rat) ≤ raw pre lo a*((hi-p:Nat):Rat)+raw pre hi a*((p-lo:Nat):Rat) := by
  let c := (10000:Rat)/((10000-a:Nat):Rat)
  have hc : 0≤c := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
  have addCast (i j k : Nat) (eq : i+j=k) : (i:Rat)+(j:Rat)=(k:Rat) := by
    simpa only [Rat.natCast_add] using congrArg (fun z : Nat => (z:Rat)) eq
  have H (k : Nat) (lk : lo≤k) := addCast (lo-1) (k-lo) (k-1) (by omega)
  have M := addCast (p-1) (hi-p) (hi-1) (by omega)
  have C (i : Nat) := rate_chord (l:=((lo-1:Nat):Rat)) (x:=((p-1:Nat):Rat)) (h:=((hi-1:Nat):Rat))
    (a:=(a:Rat)/10000) (Rat.natCast_pos.mpr (by omega)) (Rat.natCast_le_natCast.mpr (by omega))
    (Rat.natCast_le_natCast.mpr (by omega)) hc i
  have F (i : Nat) : rate ((p-1:Nat):Rat) ((a:Rat)/10000) c i*((hi-lo:Nat):Rat) ≤
      rate ((lo-1:Nat):Rat) ((a:Rat)/10000) c i*((hi-p:Nat):Rat)+
      rate ((hi-1:Nat):Rat) ((a:Rat)/10000) c i*((p-lo:Nat):Rat) := by
    have := H p low; have := H hi (by omega); have := C i; grind only
  simp only [raw_rate pre (by omega : 1<p) cap,raw_rate pre large cap,raw_rate pre (by omega : 1<hi) cap,value]
  rw [← expectation_scale,← expectation_scale,← expectation_scale,← expectation_add]
  exact expectation_ordered pre (by simp) (fun ds _ => F ds.length)

structure Tariff where
  startLo : Nat
  startHi : Nat
  endLo : Nat
  endHi : Nat

def Tariff.slope (q : Tariff) : Rat :=
  (q.endHi:Rat)-q.endLo-q.startHi+q.startLo

def Tariff.line (q : Tariff) (n w j u : Rat) : Rat :=
  n*w*q.startLo + n*u*((q.startHi:Rat)-q.startLo) +
    j*w*((q.endLo:Rat)-q.startLo) + j*u*q.slope

theorem stage_tariff (pre taken : List PrimeStage) (b : PrimeStage)
    (same : ∀ c∈taken,c.depth=b.depth ∧ c.δ=b.δ ∧ b.prime≤c.prime)
    {lo p hi a n : Nat} (large : 1<lo) (low : lo≤p) (high : p≤hi) (cap : a≤5000)
    (len : taken.length≤n) (q : Tariff)
    (sl : raw pre lo a*(scale:Rat)≤q.startLo) (sh : raw pre hi a*(scale:Rat)≤q.startHi)
    (el : raw (pre++List.replicate n b) lo a*(scale:Rat)≤q.endLo)
    (eh : raw (pre++List.replicate n b) hi a*(scale:Rat)≤q.endHi) :
    raw (pre++taken) p a*(scale:Rat)*((n*(hi-lo):Nat):Rat) ≤ q.line n (hi-lo:Nat) taken.length (p-lo:Nat) := by
  let j := taken.length
  have rank (t : Nat) (ht : 1<t) (x X : Nat) (hx : raw pre t a*(scale:Rat)≤x)
      (hX : raw (pre++List.replicate n b) t a*(scale:Rat)≤X) :
      (n:Rat)*raw (pre++taken) t a*(scale:Rat)≤((n-j:Nat):Rat)*x+(j:Rat)*X := by
    have m := Rat.mul_le_mul_of_nonneg_right (rank_endpoint pre taken b same ht cap len) (Rat.natCast_nonneg (a:=scale))
    have l := Rat.mul_le_mul_of_nonneg_left hx (Rat.natCast_nonneg (a:=n-j))
    have r := Rat.mul_le_mul_of_nonneg_left hX (Rat.natCast_nonneg (a:=j))
    dsimp only [j] at *; grind only
  have L := Rat.mul_le_mul_of_nonneg_right (rank lo large _ _ sl el) (Rat.natCast_nonneg (a:=hi-p))
  have R := Rat.mul_le_mul_of_nonneg_right (rank hi (by omega) _ _ sh eh) (Rat.natCast_nonneg (a:=p-lo))
  have C := Rat.mul_le_mul_of_nonneg_right (raw_chord (pre++taken) large low high cap)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.natCast_nonneg (a:=scale)))
  have addCast (i j k : Nat) (eq : i+j=k) : (i:Rat)+(j:Rat)=(k:Rat) := by
    simpa only [Rat.natCast_add] using congrArg (fun z : Nat => (z:Rat)) eq
  have eqJ := addCast (n-j) j n (Nat.sub_add_cancel len)
  have eqW := addCast (hi-p) (p-lo) (hi-lo) (by omega)
  have combine : raw (pre++taken) p a*(scale:Rat)*((n*(hi-lo):Nat):Rat) ≤
       (((n-j:Nat):Rat)*q.startLo+(j:Rat)*q.endLo)*((hi-p:Nat):Rat)+
       (((n-j:Nat):Rat)*q.startHi+(j:Rat)*q.endHi)*((p-lo:Nat):Rat) := by
    rw [Rat.natCast_mul]; grind only
  apply Rat.le_trans combine
  change _ ≤ q.line n (hi-lo:Nat) j (p-lo:Nat)
  unfold Tariff.line Tariff.slope
  rw [show ((n-j:Nat):Rat)=(n:Rat)-j by grind only,show ((hi-p:Nat):Rat)=((hi-lo:Nat):Rat)-((p-lo:Nat):Rat) by grind only]
  grind only

end CoveringSystems.BandSieve
