import CoveringSystems.BandOdds

namespace CoveringSystems.BandSieve
open PrimeStage DivisorModel

def primeValues (bs : List PrimeStage) := bs.map (fun b => (b.prime:Rat))

def oddsSum (bs : List PrimeStage) := (bs.map (fun b => (atPrime b).two/(atPrime b).z)).sum
def thirdSum (bs : List PrimeStage) := (bs.map (fun b => (atPrime b).three/(atPrime b).z)).sum
def zeroMass (bs : List PrimeStage) := (bs.map (fun b => (atPrime b).z)).prod

theorem sum_bound_at (xs : List α) (f : α → Rat) {v : Rat} (bound : ∀ x∈xs,f x≤v) :
    (xs.map f).sum≤(xs.length:Rat)*v := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih =>
    have t := ih (fun q hq => bound q (by simp [hq]))
    have h := bound x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

theorem inv_order {x y : Rat} (pos : 0<x) (le : x≤y) : y⁻¹≤x⁻¹ := by
  have yp : 0<y := by grind only
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]
  have H := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr yp))
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt yp)] at H

structure Range (bs : List PrimeStage) (l h c : Rat) : Prop where
  positive : 0<c
  left : c<l
  aboveOne : 1<l
  stages : ∀ b∈bs, l≤(b.prime:Rat) ∧ (b.prime:Rat)≤h ∧ Fibre.cap b.δ=c ∧ 2≤b.depth

theorem zero_bound {bs : List PrimeStage} {l h c : Rat} (r : Range bs l h c)
    (nonempty : bs≠[]) (meanPos : 0<1-c*(bs.length:Rat)/(primeValues bs).sum) :
    zeroMass bs≤(1-c*(bs.length:Rat)/(primeValues bs).sum)^bs.length := by
  let ps := primeValues bs
  have same : bs.map (fun b => (atPrime b).z)=ps.map (fun p => 1-c*p⁻¹) := by
    unfold ps primeValues; rw [List.map_map]; apply List.map_congr_left
    intro b hb
    obtain ⟨lo,_,cap,d⟩ := r.stages b hb
    have facts := atPrime_facts b d (by rw [cap]; have := r.left; grind only)
    rw [facts.2.1,cap]; rfl
  have good (p : Rat) (hp : p∈ps) : c<p := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp; have := r.left; have := (r.stages b hb).1; grind only
  have pos (p : Rat) (hp : p∈ps) : 0<p := by have := r.positive; have := good p hp; grind only
  have length : ps.length=bs.length := List.length_map ..
  have H := zero_product ps (Rat.le_of_lt r.positive) (by intro eq; have z := List.length_eq_zero_iff.mp
                                                            (show bs.length=0 by rw [← length,eq]; rfl); contradiction)
    pos (fun p hp => by
      have hh := Rat.mul_lt_mul_of_pos_right (good p hp) (Rat.inv_pos.mpr (pos p hp))
      rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (pos p hp))] at hh; exact Rat.le_of_lt hh)
    (by simpa only [length] using meanPos)
  unfold zeroMass; rw [same]; rwa [length] at H

theorem odds_bound {bs : List PrimeStage} {l h c : Rat} (r : Range bs l h c) :
    oddsSum bs*((l-c)*(h-c)) ≤ 2*c*((bs.length:Rat)*(l+h-c)-(primeValues bs).sum) := by
  by_cases empty : bs=[]
  · subst bs; simp [oddsSum,primeValues,Rat.zero_mul]; grind only
  have pair : l≤h := by
    cases bs with
    | nil => contradiction
    | cons b bs => obtain ⟨lo,hi,_,_⟩ := r.stages b (by simp); exact Rat.le_trans lo hi
  let ps := primeValues bs
  have each (b : PrimeStage) (hb : b∈bs) : (atPrime b).two/(atPrime b).z≤2*c*((b.prime:Rat)-c)⁻¹ := by
    obtain ⟨lo,_,cap,d⟩ := r.stages b hb
    have facts := atPrime_facts b d (by rw [cap]; have := r.left; grind only)
    simpa only [cap,Rat.div_def] using facts.2.2.2.2.1
  have sum := FixedLaw.sum_bound each
  have bounds (p : Rat) (hp : p∈ps) : l≤p ∧ p≤h := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp; have H := r.stages b hb; exact ⟨H.1,H.2.1⟩
  have chord := reciprocal_secant_sum ps r.left bounds
  have eq : (bs.map (fun b => 2*c*((b.prime:Rat)-c)⁻¹)).sum=2*c*(ps.map (fun p => (p-c)⁻¹)).sum := by
    rw [← FixedLaw.sum_scale]; simp [ps,primeValues,List.map_map,Function.comp_def]
  rw [eq] at sum
  have hl := r.left
  have den := Rat.mul_nonneg (show 0≤l-c by grind only) (show 0≤h-c by grind only)
  have H := Rat.mul_le_mul_of_nonneg_right sum den
  have C := Rat.mul_le_mul_of_nonneg_left chord (show 0≤2*c by have := r.positive; grind only)
  have len : ps.length=bs.length := List.length_map ..
  rw [len] at C
  unfold oddsSum; change _ ≤ 2*c*(_-ps.sum); grind only

theorem triple_odds_bound {bs : List PrimeStage} {l h c : Rat} (r : Range bs l h c) :
    thirdSum bs ≤ (bs.length:Rat)*(3*c/(l*(l-c))) := by
  apply sum_bound_at
  intro b hb
  obtain ⟨lo,_,cap,dep⟩ := r.stages b hb
  have facts := atPrime_facts b dep (by rw [cap]; have := r.left; grind only)
  have F := facts.2.2.2.2.2; rw [cap] at F
  apply Rat.le_trans F
  have lpos : 0<l := by have := r.positive; have := r.left; grind only
  have left := r.left
  have delta : 0<l-c := by grind only
  have step1 := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt delta)
  have step2 := Rat.mul_le_mul_of_nonneg_left (show l-c≤(b.prime:Rat)-c by grind only)
    (show 0≤(b.prime:Rat) by grind only)
  exact Rat.mul_le_mul_of_nonneg_left (inv_order (Rat.mul_pos lpos delta) (Rat.le_trans step1 step2))
    (show 0≤3*c by have := r.positive; grind only)

end CoveringSystems.BandSieve
