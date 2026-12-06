import CoveringSystems.SavingFarStage

namespace CoveringSystems.SavingLedger.FarBand
open DivisorModel PrimeStage BandSieve

structure Block (bs : List PrimeStage) where
  low : Nat
  high : Nat
  cap : Rat
  large : 13225≤low
  ordered : low≤high
  nonnegative : 0≤cap
  below : cap<1
  stages : ∀ b∈bs, low≤b.prime ∧ b.prime≤high ∧ b.δ=cap ∧ 1≤b.depth

def Block.stay {bs} (B : Block bs) := 1-Fibre.cap B.cap*(B.low:Rat)⁻¹
def Block.hit {bs} (B : Block bs) := (B.high:Rat)⁻¹*(1-(B.low:Rat)⁻¹)

theorem Block.coefficients {bs} (B : Block bs) (b : PrimeStage) (mem : b∈bs) :
    B.stay≤1-Fibre.cap b.δ*b.u ∧ B.hit≤b.u*(1-b.u) ∧ Fibre.cap B.cap*B.hit≤Fibre.cap b.δ*b.u*(1-b.u) := by
  obtain ⟨low,high,cap,_⟩:=B.stages b mem
  have large:=B.large
  have L := inv_order (Rat.natCast_pos.mpr (by omega : 0<B.low)) (Rat.natCast_le_natCast.mpr low)
  have U := inv_order (Rat.natCast_pos.mpr (by have := b.oneLt; omega : 0<b.prime)) (Rat.natCast_le_natCast.mpr high)
  change b.u≤(B.low:Rat)⁻¹ at L
  change (B.high:Rat)⁻¹≤b.u at U
  have one := inv_order (x:=1) (y:=(B.low:Rat)) (by decide +kernel) (by exact Rat.natCast_le_natCast.mpr (by omega : 1≤B.low))
  have invOne : (1:Rat)⁻¹=1 := by decide +kernel
  rw [invOne] at one
  have cpos:=Rat.le_of_lt (Fibre.cap_pos B.below)
  have zero := Rat.mul_le_mul_of_nonneg_left L cpos
  have X := Rat.mul_le_mul_of_nonneg_right U (show 0≤1-(B.low:Rat)⁻¹ by grind only)
  have Y := Rat.mul_le_mul_of_nonneg_left (show 1-(B.low:Rat)⁻¹≤1-b.u by grind only) (Rat.le_of_lt b.u_pos)
  have H := Rat.le_trans X Y
  rw [cap]; dsimp only [Block.stay,Block.hit]
  exact ⟨by grind only,H,by simpa only [Rat.mul_assoc] using Rat.mul_le_mul_of_nonneg_left H cpos⟩

theorem Block.hit_nonneg {bs} (B : Block bs) : 0≤B.hit := by
  have l:=B.large; have h:=B.ordered
  have invO := inv_order (x:=1) (y:=(B.low:Rat)) (by decide +kernel) (Rat.natCast_le_natCast.mpr (by omega : 1≤B.low))
  have e : (1:Rat)⁻¹=1 := by decide +kernel
  rw [e] at invO
  exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega : 0<B.high)))) (by grind only)

theorem Block.stay_le {bs} (B : Block bs) : B.stay≤1 := by
  have L:=B.large
  have H:=Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos B.below)) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega : 0<B.low))))
  dsimp only [Block.stay]; grind only

def scaled (x : Nat) := (x:Rat)/(probScale:Rat)

theorem scaled_nonnegative (x : Nat) : 0≤scaled x :=
  Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel : (0:Rat)≤(probScale:Rat)⁻¹)

theorem scaled_bound {x : Nat} {u : Rat} (le : (x:Rat)≤(probScale:Rat)*u) : scaled x≤u := by
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<(probScale:Rat))
  rw [scaled,Rat.div_mul_cancel (by decide +kernel : (probScale:Rat)≠0)]; rwa [Rat.mul_comm]

def weighted (terms : Nat) (w v : Nat → Nat) := ((List.range terms).map (fun i => w i*v i)).sum/probScale

theorem weighted_binary (n terms h : Nat) {z d : Rat} (zn : 0≤z) (prob : z≤1) (dn : 0≤d)
    (w v : Nat → Nat) (f : Nat → Rat) (fn : ∀ i,0≤f i)
    (weights : ∀ j,j<terms → scaled (w j)≤z^n*coefficient (n:Rat) j*d^j)
    (values : ∀ j,j<terms → scaled (v j)≤f (h*2^j)) :
    scaled (weighted terms w v)≤binary z d f n h := by
  let t:=fun j => coefficient (n:Rat) j*d^j*f (h*2^j)
  have S : 0<(probScale:Rat) := by decide +kernel
  have bound (j : Nat) (hj : j∈List.range terms) :
      ((w j*v j:Nat):Rat)≤(probScale:Rat)*((probScale:Rat)*(z^n*t j)) := by
    have I:=List.mem_range.mp hj
    have W:=Rat.mul_le_mul_of_nonneg_right (weights j I) (scaled_nonnegative (v j))
    have co : 0≤z^n*coefficient (n:Rat) j*d^j :=Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg zn) (coefficient_positive n j)) (Rat.pow_nonneg dn)
    have V:=Rat.mul_le_mul_of_nonneg_left (values j I) co
    have E:=Rat.mul_le_mul_of_nonneg_left (Rat.le_trans W V) (Rat.mul_nonneg (Rat.le_of_lt S) (Rat.le_of_lt S))
    have eq (b : Nat) : (probScale:Rat)*scaled b=b := by rw [Rat.mul_comm,scaled,Rat.div_mul_cancel (Rat.ne_of_gt S)]
    rw [Rat.natCast_mul,←eq (w j),←eq (v j)]
    dsimp only [t]; grind only
  have B:=FixedLaw.sum_bound bound
  have cast (xs : List Nat) (g : Nat → Nat) : ((xs.map g).sum:Rat)=(xs.map (fun x => (g x:Rat))).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
  have endBound:=retain_binary n terms zn prob dn f fn h
  have scaledSum (xs : List Nat) (g : Nat → Rat) (m : Rat) : (xs.map (fun j => m*g j)).sum=m*(xs.map g).sum := by
    induction xs with
    | nil => simp [Rat.mul_zero]
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]
  rw [scaledSum,scaledSum,scaledSum] at B
  apply Rat.le_trans _ endBound
  apply scaled_bound
  apply FixedLaw.floor_bound (by decide +kernel : 0<probScale)
  rw [cast]; change _≤(probScale:Rat)*(z^n*((List.range terms).map t).sum)*probScale
  grind only

end CoveringSystems.SavingLedger.FarBand
