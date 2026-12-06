import CoveringSystems.BandTransition

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel PrimeStage PrimeIndex

def zeroBase (a n s : Nat) := ceilQuot (scale*((10000-a)*s-10000*n)) ((10000-a)*s)
def oddsWord (lo hi a n s : Nat) :=
  let den := 10000-a
  ceilQuot (scale*20000*(n*(den*(lo+hi)-10000)-den*s)) ((den*lo-10000)*(den*hi-10000))

/-- The arithmetic side conditions have bounded exponents except for the
dyadic survival power, which the kernel checks by repeated squaring. -/
def sideCheck (lo hi a n s : Nat) (k : Coefficients) : Bool :=
  let l := (lo:Rat)
  let h := (hi:Rat)
  let c := Fibre.cap ((a:Rat)/10000)
  let N := (n:Rat)
  let S := (scale:Rat)
  let z := (zeroBase a n s:Rat)
  let Z := (powerUp (zeroBase a n s) n:Rat)
  let u := (oddsWord lo hi a n s:Rat)/S
  let v := N*(3*c/(l*(l-c)))
  let x := 1-c*N/(s:Rat)
  let M := exceed c l n
  let A := N*(2*c*l⁻¹)
  let B := N*(3*c*(l⁻¹)^2)
  let C := N*(c*(l⁻¹)^3*(4+(l-1)⁻¹))
  decide (0<n ∧ l≤h ∧ 0<c ∧ c<l ∧ 1<l ∧ 0<x ∧ x*S≤z ∧ 0≤u ∧
    2*c*(N*(l+h-c)-(s:Rat))≤u*((l-c)*(h-c)) ∧ 0≤v ∧
    0<1-N*(c*(l-1)⁻¹) ∧ (M*C+M*B^2/2+M*A^9/(factorial 9:Rat))*S≤(k.rest:Rat)) &&
  (List.range 9).all fun j => decide (0<(factorial j:Rat) ∧
    Z*u^j≤(k.packet.doubles j:Rat)*(factorial j:Rat) ∧
    Z*u^j*v≤(k.packet.triples j:Rat)*(factorial j:Rat))

private theorem sumPositive (xs : List Rat) (h : ∀ x∈xs,0≤x) : 0≤xs.sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => exact Rat.add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem pure_pos (xs : List Weights) (h : ∀ x∈xs,permissible x) (j : Nat) : 0≤twos xs j := by
  induction xs generalizing j with
  | nil => cases j <;> simp only [twos,coeff,List.map_nil] <;> decide +kernel
  | cons x xs ih =>
    have f := h x (by simp)
    have rest := ih (fun q hq => h q (by simp [hq]))
    cases j with
    | zero => exact Rat.mul_nonneg (Rat.le_of_lt f.1) (rest 0)
    | succ j => exact Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt f.1) (rest _)) (Rat.mul_nonneg f.2.1 (rest _))

private theorem powers_order {x y : Rat} (hx : 0≤x) (le : x≤y) (j : Nat) : x^j≤y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih hx
    have b := Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (n:=j) (Rat.le_trans hx le))
    rw [Rat.pow_succ,Rat.pow_succ]; exact Rat.le_trans a b

theorem packet_sound (bs : List PrimeStage) (lo hi a n s : Nat) (k : Coefficients)
    (len : bs.length=n) (sum : (primeValues bs).sum=(s:Rat))
    (span : ∀ b∈bs, (lo:Rat)≤(b.prime:Rat) ∧ (b.prime:Rat)≤(hi:Rat) ∧ b.δ=(a:Rat)/10000 ∧ 2≤b.depth)
    (ok : sideCheck lo hi a n s k=true) : PacketValid bs k.packet := by
  let l := (lo:Rat); let h := (hi:Rat); let c := Fibre.cap ((a:Rat)/10000)
  let S := (scale:Rat); let N := (n:Rat)
  let U := (oddsWord lo hi a n s:Rat)/S
  let V := N*(3*c/(l*(l-c)))
  let Z := (powerUp (zeroBase a n s) n:Rat)
  let x := 1-c*N/(s:Rat)
  let laws := (bs.map sizeLaw).map lawWeights
  let z := zeroMass bs; let u := oddsSum bs
  obtain ⟨hb,hk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨count,lohi,hc,left,large,positive,base,up,sec,vpos,valid,err⟩ := of_decide_eq_true hb
  have r : Range bs l h c := ⟨hc,left,large,by
    intro b mem; obtain ⟨low,high,cap,depth⟩ := span b mem; exact ⟨low,high,congrArg Fibre.cap cap,depth⟩⟩
  have positiveW (v : Weights) (hv : v∈laws) : permissible v := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    obtain ⟨low,_,cap,d⟩ := r.stages b hb
    exact (atPrime_facts b d (by rw [cap]; grind only)).1
  have zero := zero_bound r (by intro eq; rw [eq] at len; simp at len; omega)
    (by rw [len,sum]; exact positive)
  rw [len,sum] at zero
  have pw := powerUp_sound (Rat.le_of_lt positive) (zeroBase a n s) base n
  have surv : z*S≤Z := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right zero (Rat.natCast_nonneg (a:=scale))) pw
  have ch := odds_bound r
  rw [len,sum] at ch
  have diff : 0<(l-c)*(h-c) := Rat.mul_pos (by grind only) (by grind only)
  have odds : u≤U := Rat.le_of_mul_le_mul_right (Rat.le_trans ch sec) diff
  have uPositive : 0≤u := by
    apply sumPositive; intro v hv; obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hv
    have f := positiveW (atPrime b) (List.mem_map.mpr ⟨sizeLaw b,List.mem_map.mpr ⟨b,hm,rfl⟩,rfl⟩)
    exact Rat.mul_nonneg f.2.1 (Rat.le_of_lt (Rat.inv_pos.mpr f.1))
  have triple := triple_odds_bound r
  rw [len] at triple
  have hmk (j : Nat) (hj : j<9) := of_decide_eq_true (List.all_eq_true.mp hk j (List.mem_range.mpr hj))
  have zeroEq : (laws.map Weights.z).prod=z := by simp [laws,z,zeroMass,atPrime,List.map_map,Function.comp_def]
  have oddsEq : (laws.map (fun v => v.two/v.z)).sum=u := by simp [laws,u,oddsSum,atPrime,List.map_map,Function.comp_def]
  have thirdEq : (laws.map (fun v => v.three/v.z)).sum=thirdSum bs := by simp [laws,thirdSum,atPrime,List.map_map,Function.comp_def]
  have abstract (j : Nat) : (factorial j:Rat)*twos laws j*S≤Z*U^j := by
    have math := doubles_bound laws positiveW j
    rw [zeroEq,oddsEq] at math
    have v := Rat.mul_le_mul_of_nonneg_right math (Rat.natCast_nonneg (a:=scale))
    have R := Rat.mul_le_mul_of_nonneg_right surv (Rat.pow_nonneg (n:=j) uPositive)
    have U' := Rat.mul_le_mul_of_nonneg_left (powers_order uPositive odds j) (Rat.natCast_nonneg (a:=powerUp (zeroBase a n s) n))
    change Z*u^j≤Z*U^j at U'; grind only
  constructor
  · intro j hj
    obtain ⟨fact,limit,_⟩ := hmk j hj
    apply Rat.le_of_mul_le_mul_right _ fact
    change twos laws j*S*(factorial j:Rat) ≤ _
    have H := Rat.le_trans (abstract j) limit
    grind only
  · intro j hj
    obtain ⟨fact,_,limit⟩ := hmk j hj
    have three := oneThree_le laws positiveW j
    rw [thirdEq] at three
    have raw := Rat.le_trans three (Rat.mul_le_mul_of_nonneg_left triple (pure_pos laws positiveW j))
    have F := Rat.mul_le_mul_of_nonneg_right raw (Rat.mul_nonneg (Rat.natCast_nonneg (a:=scale)) (Rat.le_of_lt fact))
    have V' := Rat.mul_le_mul_of_nonneg_right (abstract j) vpos
    change _≤Z*U^j*V at V'
    apply Rat.le_of_mul_le_mul_right _ fact
    change oneThree laws j*S*(factorial j:Rat)≤_
    change oneThree laws j*(S*(factorial j:Rat))≤twos laws j*V*(S*(factorial j:Rat)) at F
    change Z*U^j*V≤_ at limit; grind only
  · have E := band_errors r (by rw [len]; exact valid)
    simp only [len] at E
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right E (Rat.natCast_nonneg (a:=scale))) err

end CoveringSystems.BandSieve
