import CoveringSystems.SavingFarHeight

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage BandSieve

private theorem far_unit_low (b : PrimeStage) (big : 13225≤b.prime) : b.u≤localLoad 13225 1 b := by
  change _≤Geometric.finite 13225 1 b.prime b.u (b.depth+1)
  rw [Geometric.finite_step,Nat.one_mul,ite_eq_left big]
  have H := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) (show 0≤Geometric.finite 13225 b.prime b.prime b.u b.depth from
    weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos)))
  grind only

private theorem far_unit_high (b : PrimeStage) (_big : 13225≤b.prime) : localLoad 13225 1 b≤inverseGap b := by
  have H:=Early.columnAt_bound b (d:=1) (by decide) 0 (b.depth+1)
  change Geometric.finite 13225 1 b.prime b.u (b.depth+1)≤_
  simpa only [Early.columnAt,Rat.natCast_ofNat,Rat.pow_zero,Rat.mul_one,Rat.one_mul] using H

private theorem far_hinge_mono (b : PrimeStage) (j h : Nat) {x y : Rat} (le : x≤y) :
    farHinge b.δ x j h≤farHinge b.δ y j h := by
  have A:=Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a:=h))
  have B:=Rat.mul_le_mul_of_nonneg_left A (Rat.natCast_nonneg (a:=j+2))
  unfold farHinge; apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind

theorem far_local_lower (b : PrimeStage) {hi : Nat} (big : 13225≤b.prime) (high : b.prime≤hi) (depth : 1≤b.depth)
    (r j : Nat) (rp : 0<r) (ds : List Nat) (pos : ∀ t∈ds,0<t) :
    farHinge b.δ (hi:Rat)⁻¹ j ds.length≤chargeDelta 13225 r j b ds := by
  rw [far_charge b big depth r j rp ds pos]; apply far_hinge_mono
  have L := inv_order (Rat.natCast_pos.mpr (by omega : 0<b.prime)) (Rat.natCast_le_natCast.mpr high)
  exact Rat.le_trans L (far_unit_low b big)

theorem far_load_upper (b : PrimeStage) {lo h : Nat} (big : 13225≤b.prime) (low : lo≤b.prime) (small : 1<lo)
    (depth : 1≤b.depth) (ds : List Nat) (pos : ∀ t∈ds,0<t) (height : ds.length≤h) :
    linearValue (fun i => localLoad 13225 i b) ds≤(h:Rat)*((lo:Rat)-1)⁻¹ := by
  rw [far_linear b big depth ds pos]
  have l := Rat.mul_le_mul_of_nonneg_left (far_unit_high b big) (Rat.natCast_nonneg (a:=ds.length))
  have left := Rat.natCast_le_natCast.mpr low
  have loOne := Rat.natCast_lt_natCast.mpr small
  have gap := inv_order (x:=((lo:Rat)-1)) (y:=((b.prime:Rat)-1)) (by grind only) (by grind only)
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr height) (Rat.le_of_lt (inverseGap_pos b))
  have h2 := Rat.mul_le_mul_of_nonneg_left gap (Rat.natCast_nonneg (a:=h)); exact Rat.le_trans l (Rat.le_trans h1 h2)

theorem later_one (b : PrimeStage) {tail bs : List PrimeStage} (sub : tail.Sublist bs) (ds : List Nat)
    {hi : Nat} (high : b.prime≤hi) {x : Rat} (non : 0≤x) (bound : x≤delta 13225 b.prime 0 tail ds) :
    (hi:Rat)⁻¹*x≤b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds) := by
  have F := response_sample (K:=13225) b sub ds (k:=1) (by omega) (fun _ => x) (by intro i h; simpa only [show i=0 by omega] using bound)
  have L:=inv_order (Rat.natCast_pos.mpr (by have := b.oneLt; omega : 0<b.prime)) (Rat.natCast_le_natCast.mpr high)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right L non)
  change b.u*x≤_
  simpa only [List.range_one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add,Rat.pow_one,Rat.add_zero] using F

theorem band_reward (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) {upper x : Rat}
    (load : linearValue (fun i => localLoad 13225 i b) ds≤upper) (low : upper≤b.δ) (non : 0≤x)
    (pay : x≤b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost 13225 bs (extend b.prime ds v))-scalarCost 13225 bs ds)) :
    let L:=linearValue (fun i => localLoad 13225 i b) ds
    let B:=b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost 13225 bs (extend b.prime ds v))-scalarCost 13225 bs ds)
    let reward:=min ((Fibre.cap b.δ-Fibre.cap upper)*x) ((b.δ-upper)*Fibre.cap b.δ)
    reward≤(Fibre.cap b.δ-Fibre.goodDensity b.δ L)*B ∧ reward≤Bellman.penalty b.δ L := by
  let L:=linearValue (fun i => localLoad 13225 i b) ds
  let B:=b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost 13225 bs (extend b.prime ds v))-scalarCost 13225 bs ds)
  have under : L≤b.δ := Rat.le_trans load low
  have small := Fibre.cap_mono low b.delta_lt
  have left := Fibre.cap_mono load (by have := b.delta_lt; grind only)
  have T:=Rat.mul_le_mul_of_nonneg_right (show Fibre.cap b.δ-Fibre.cap upper≤Fibre.cap b.δ-Fibre.cap L by grind only) non
  have U:=Rat.mul_le_mul_of_nonneg_left pay (show 0≤Fibre.cap b.δ-Fibre.cap L by grind only)
  have P:=Rat.mul_le_mul_of_nonneg_right (show b.δ-upper≤b.δ-L by grind only) (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  change _≤(Fibre.cap b.δ-Fibre.goodDensity b.δ L)*B ∧ _≤Bellman.penalty b.δ L
  unfold Fibre.goodDensity Bellman.penalty Fibre.charge; rw [ite_eq_left under,ite_eq_left under]; dsimp only [B] at *; grind

end CoveringSystems.SavingLedger
