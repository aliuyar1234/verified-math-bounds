import CoveringSystems.Unrestricted
import CoveringSystems.SparseLaw

namespace CoveringSystems.DivisorModel
open PrimeStage

theorem positive_mean (b : PrimeStage) (n : Nat) (x : Rat) :
    mass (Exponent.positiveLaw b.u n) (fun v => x+(v : Rat)) ≤ x+1+inverseGap b := by
  have hu := Rat.le_of_lt b.u_pos
  have hv := Rat.le_of_lt (inverseGap_pos b)
  have he := inverseGap_identity b
  induction n generalizing x with
  | zero => simp [Exponent.positiveLaw,mass]; grind only
  | succ n ih =>
    rw [Exponent.positiveLaw,mass, Exponent.mass_map_scale _ (·+1) _ b.u]
    rw [mass_congr _ (f := fun v : Nat => x+((v+1 : Nat) : Rat)) (g := fun v => x+1+(v : Rat))
      (fun v => by simp; grind only)]
    have hl := Rat.mul_le_mul_of_nonneg_left (ih (x+1)) hu
    simp only [Rat.natCast_ofNat]; grind only

def firstFactor (b : PrimeStage) := 1+Fibre.cap b.δ*inverseGap b

theorem capped_mean (b : PrimeStage) : mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
    (fun v => 1+(v : Rat)) ≤ firstFactor b := by
  rw [Exponent.law_mean]; unfold firstFactor
  have hp := Rat.mul_le_mul_of_nonneg_left (positive_mean b b.depth 1)
    (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos))
  have he := congrArg (Fibre.cap b.δ * ·) (inverseGap_identity b)
  simp; grind only

theorem expectation_step (b : PrimeStage) (bs : List PrimeStage) (f : List Nat → Rat) (ds : List Nat) :
    expectation (b::bs) f ds = mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun v => expectation bs f (extend b.prime ds v)) := by
  rw [Exponent.law_mean]; rfl

theorem law_positive (b : PrimeStage) : Positive (Exponent.law b.u (Fibre.cap b.δ) b.depth) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl | hz
  · change 0 ≤ 1 - Fibre.cap b.δ*b.u; have := b.cap_bound; grind only
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp hz
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos))
      (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one _ x h)

theorem first_prod_nonneg (bs : List PrimeStage) : 0 ≤ (bs.map firstFactor).prod := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have h := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt (inverseGap_pos b))
    exact Rat.mul_nonneg (by unfold firstFactor; grind only) ih

theorem mean_height (bs : List PrimeStage) (ds : List Nat) :
    expectation bs (fun xs => (xs.length : Rat)) ds ≤ (ds.length : Rat)*(bs.map firstFactor).prod := by
  induction bs generalizing ds with
  | nil => simp [expectation]
  | cons b bs ih =>
    rw [expectation_step]
    have h := mass_mono (law_positive b) (fun v => ih (extend b.prime ds v))
    let k := (ds.length : Rat)*(bs.map firstFactor).prod
    have he (v : Nat) : ((extend b.prime ds v).length : Rat)*(bs.map firstFactor).prod = (1+(v : Rat))*k := by
      rw [length_extend,Rat.natCast_mul,Rat.natCast_add]; dsimp [k]; grind only
    simp only [he,mass_mul_right,List.map_cons,List.prod_cons] at h ⊢
    have hi := Rat.mul_le_mul_of_nonneg_right (capped_mean b) (Rat.mul_nonneg (Rat.natCast_nonneg (a := ds.length)) (first_prod_nonneg bs))
    dsimp [k] at h; grind only

/-- A linear majorant for pruning very high divisor states. -/
theorem unrestricted_reference (K : Nat) (bs : List PrimeStage) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    scalarCost K bs ds ≤ (ds.length : Rat)*((bs.map firstFactor).prod-1) := by
  induction bs generalizing ds with
  | nil => simp [scalarCost]; grind only
  | cons b bs ih =>
    let f := (bs.map firstFactor).prod
    have hcap := Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
    have hδ := b.δNonneg
    have hprod (cs : List PrimeStage) : 1 ≤ (cs.map firstFactor).prod := by
      induction cs with
      | nil => exact Rat.le_refl
      | cons c cs hi =>
        have hp := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos c.delta_lt)) (Rat.le_of_lt (inverseGap_pos c))
        have hh := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ firstFactor c by unfold firstFactor; grind only) (first_prod_nonneg cs)
        simp only [List.map_cons,List.prod_cons]; grind only
    have hnow := Rat.mul_le_mul_of_nonneg_right (load_unrestricted K ds b hd) hcap
    have hload := weight_nonneg ds (fun d => localLoad K d b) (fun d => load_nonneg K d b)
    have hcharge : Fibre.charge b.δ ((ds.map (fun d => localLoad K d b)).sum) ≤
        (ds.length : Rat)*inverseGap b*Fibre.cap b.δ := by
      have H := Rat.mul_nonneg hload hcap
      have D := Rat.mul_nonneg hδ hcap
      unfold Fibre.charge; split <;> grind only
    let k := (ds.length : Rat)*(f-1)
    let μ := Exponent.law b.u (Fibre.cap b.δ) b.depth
    have hp (v : Nat) := ih (extend b.prime ds v) (positive_extend (by have := b.oneLt; omega : 0 < b.prime) hd v)
    have he (v : Nat) : ((extend b.prime ds v).length : Rat)*((bs.map firstFactor).prod-1) = (1+(v : Rat))*k := by
      rw [length_extend,Rat.natCast_mul,Rat.natCast_add]; dsimp [k,f]; grind only
    have h := mass_mono (law_positive b) hp
    simp only [he,mass_mul_right] at h
    have hn : 0 ≤ k := Rat.mul_nonneg Rat.natCast_nonneg (by have := hprod bs; dsimp [f]; grind)
    have hm := Rat.mul_le_mul_of_nonneg_right (capped_mean b) hn
    have hstep : scalarCost K (b::bs) ds = Fibre.charge b.δ ((ds.map (fun d => localLoad K d b)).sum)+
      mass μ (fun v => scalarCost K bs (extend b.prime ds v)) := by rw [Exponent.law_mean]; rfl
    rw [hstep]; dsimp [k,f] at h hm; simp only [List.map_cons,List.prod_cons,firstFactor] at hm ⊢; dsimp [μ]; grind only

end CoveringSystems.DivisorModel
