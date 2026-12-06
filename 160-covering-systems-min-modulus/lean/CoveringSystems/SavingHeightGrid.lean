import CoveringSystems.SavingFarTransition

namespace CoveringSystems.SavingLedger.FarBand
open DivisorModel PrimeStage

structure Grid where
  size : Nat
  low : Nat → Nat
  place : Nat → Nat

def Grid.Interval (g : Grid) (i h : Nat) := i<g.size ∧ g.low i≤h ∧ h<g.low (i+1)

def Grid.gain (g : Grid) (v : Nat → Nat) (h : Nat) :=
  let i:=g.place h
  if i<g.size ∧ g.low i≤h ∧ h<g.low (i+1) then v i else 0

def Grid.jet (g : Grid) (v : Nat → Nat) (h : Nat) :=
  let i:=g.place h
  if i≤g.size ∧ 0<g.low i ∧ g.low i≤h then v i*h/g.low i else 0

def Grid.Gains (g : Grid) (bs : List PrimeStage) (v : Nat → Nat) :=
  ∀ i ds,g.Interval i ds.length → (∀ t∈ds,0<t) → scaled (v i)≤saving 13225 bs ds

def Grid.Jets (g : Grid) (bs : List PrimeStage) (j : Nat) (v : Nat → Nat) :=
  ∀ i,i≤g.size → ∀ r,0<r → ∀ ds,ds.length=g.low i → (∀ t∈ds,0<t) → scaled (v i)≤delta 13225 r j bs ds

theorem Grid.gain_sound {g : Grid} {bs v} (old : g.Gains bs v) : Gain bs (fun h => scaled (g.gain v h)) := by
  intro ds pos
  dsimp only [Grid.gain]; split
  · rename_i hi; exact old _ ds hi pos
  · simpa only [scaled,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul] using saving_nonneg 13225 bs ds

theorem Grid.jet_sound {g : Grid} {bs j v} (old : g.Jets bs j v)
    (wide : ∀ b∈bs,13225≤b.prime ∧ 1≤b.depth) : Jet bs j (fun h => scaled (g.jet v h)) := by
  intro r rp ds pos
  dsimp only [Grid.jet]; split
  · rename_i hl
    let i:=g.place ds.length
    obtain ⟨index,positive,le⟩:=hl
    let xs:=List.replicate (g.low i) 1
    have plen : xs.length=g.low i := List.length_replicate ..
    have px : ∀ t∈xs,0<t := by intro t ht; obtain rfl : t=1 := (List.mem_replicate.mp ht).2; decide
    have h := far_increment_scale (j:=j) rp bs wide xs ds px pos (plen ▸ le)
    rw [plen] at h
    have c := Rat.mul_le_mul_of_nonneg_right (old i index r rp xs plen px) (Rat.natCast_nonneg (a:=ds.length))
    apply scaled_bound
    apply FixedLaw.floor_bound positive
    have T:=Rat.mul_le_mul_of_nonneg_left (Rat.le_trans c h) (Rat.natCast_nonneg (a:=probScale))
    have inv : scaled (v i)*(probScale:Rat)=(v i:Rat) := Rat.div_mul_cancel (by decide : (probScale:Rat)≠0)
    rw [Rat.natCast_mul]
    change (v i:Rat)*ds.length≤(probScale:Rat)*delta 13225 r j bs ds*(g.low i:Rat)
    rwa [← Rat.mul_assoc, Rat.mul_comm (probScale:Rat) (scaled (v i)), inv, ← Rat.mul_assoc] at T
  · simpa only [scaled,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul] using delta_nonneg 13225 r j bs ds

theorem jet_at_le {g : Grid} {bs j v} (old : g.Jets bs j v)
    (wide : ∀ b∈bs,13225≤b.prime ∧ 1≤b.depth) {i : Nat} (idx : i≤g.size) (positive : 0<g.low i)
    (r : Nat) (rp : 0<r) (ds : List Nat) (pos : ∀ t∈ds,0<t) (height : g.low i≤ds.length) :
    scaled (v i)≤delta 13225 r j bs ds := by
  let xs:=List.replicate (g.low i) 1
  have plen : xs.length=g.low i := List.length_replicate ..
  have px : ∀ t∈xs,0<t := by intro t ht; obtain rfl : t=1 := (List.mem_replicate.mp ht).2; decide
  have L:=far_increment_scale (j:=j) rp bs wide xs ds px pos (plen ▸ height)
  rw [plen] at L
  have B:=old i idx r rp xs plen px
  have F:=Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr height) (scaled_nonnegative (v i))
  have C:=Rat.mul_le_mul_of_nonneg_right B (Rat.natCast_nonneg (a:=ds.length))
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans F (Rat.le_trans C L)) (Rat.natCast_pos.mpr positive)

def Grid.sorted (g : Grid) := ∀ i j,i≤j → j≤g.size → g.low i≤g.low j

def Grid.located (g : Grid) := ∀ h, g.low 0≤h → h<g.low g.size → g.Interval (g.place h) h

def segmentMin (v : Nat → Nat) (l : Nat) : Nat → Nat
  | 0 => v l
  | k+1 => min (v (l+k+1)) (segmentMin v l k)

private theorem segment_min_le (v : Nat → Nat) (l u j : Nat) (low : l≤j) (high : j≤u) :
    segmentMin v l (u-l)≤v j := by
  have aux (k : Nat) (h : j≤l+k) : segmentMin v l k≤v j := by
    induction k with
    | zero =>
      have eq : j=l := by omega
      rw [eq]; exact Nat.le_refl _
    | succ k ih =>
      rw [segmentMin]
      by_cases endp : j=l+k+1
      · rw [endp]; exact Nat.min_le_left ..
      · exact Nat.le_trans (Nat.min_le_right ..) (ih (by omega))
  apply aux; omega

def Grid.rangeMin (g : Grid) (v : Nat → Nat) (l u : Nat) :=
  let i:=g.place l; let j:=g.place u
  if i≤j ∧ i<g.size ∧ j<g.size ∧ g.low i≤l ∧ u<g.low (j+1) ∧ g.low 0≤l ∧ u<g.low g.size
  then segmentMin v i (j-i) else 0

theorem Grid.range_le {g : Grid} (sort : g.sorted) (found : g.located) (v : Nat → Nat) {l u h : Nat}
    (low : l≤h) (high : h≤u) : g.rangeMin v l u≤g.gain v h := by
  dsimp only [Grid.rangeMin]; split
  · rename_i test
    obtain ⟨_,_,js,left,right,start,last⟩:=test
    obtain ⟨ks,kl,kh⟩:=found h (by omega) (by omega)
    dsimp only [Grid.gain]; rw [ite_eq_left ⟨ks,kl,kh⟩]
    apply segment_min_le
    · by_cases yes : g.place l≤g.place h
      · exact yes
      · have c:=sort (g.place h+1) (g.place l) (by omega) (by omega); omega
    · by_cases yes : g.place h≤g.place u
      · exact yes
      · have c:=sort (g.place u+1) (g.place h) (by omega) (by omega); omega
  · exact Nat.zero_le _

end CoveringSystems.SavingLedger.FarBand
