import CoveringSystems.BandReciprocals

namespace CoveringSystems.BandSieve
open PrimeIndex

/-- Sum of products over all choices of k distinct coordinates. -/
def elementary : List Rat → Nat → Rat
  | [],0 => 1
  | [],_+1 => 0
  | _::_,0 => 1
  | x::xs,k+1 => elementary xs (k+1)+x*elementary xs k

private theorem sum_nonneg (xs : List Rat) (hh : ∀ x∈xs,0≤x) : 0≤xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.add_nonneg (hh x (by simp)) (ih (fun q hq => hh q (by simp [hq])))

theorem elementary_nonneg (xs : List Rat) (hh : ∀ x∈xs,0≤x) (k : Nat) :
    0≤elementary xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp only [elementary] <;> decide +kernel
  | cons x xs ih =>
    cases k with
    | zero => change (0 : Rat)≤1; decide +kernel
    | succ k =>
      have hl := fun q hq => hh q (List.mem_cons_of_mem x hq)
      exact Rat.add_nonneg (ih hl _) (Rat.mul_nonneg (hh x (by simp)) (ih hl _))

private theorem first_order {x y : Rat} (hx : 0≤x) (hy : 0≤y) (k : Nat) :
    (x+y)^(k+1) ≥ x^(k+1)+((k : Rat)+1)*y*x^k := by
  induction k with
  | zero => simp [Rat.mul_one]; grind only
  | succ k ih =>
    have H := Rat.mul_le_mul_of_nonneg_right ih (Rat.add_nonneg hx hy)
    have C := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (show 0≤(k : Rat)+1 by have := Rat.natCast_nonneg (a:=k); grind only) hy) hy) (Rat.pow_nonneg (n:=k) hx)
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    rw [Rat.pow_succ (x+y) (k+1)]
    rw [Rat.pow_succ x (k+1),Rat.pow_succ x k] at *
    grind only

theorem factorial_bound (xs : List Rat) (nonneg : ∀ x∈xs,0≤x) (k : Nat) :
    (factorial k : Rat)*elementary xs k≤xs.sum^k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => decide +kernel
    | succ k => simp only [elementary,List.sum_nil,Rat.mul_zero]; exact Rat.pow_nonneg (Rat.le_refl (a := 0))
  | cons x xs ih =>
    cases k with
    | zero => simp [elementary,factorial,Rat.mul_one]
    | succ k =>
      have nh := fun q hq => nonneg q (List.mem_cons_of_mem x hq)
      have I := ih nh (k+1)
      have J := ih nh k
      have P := first_order (sum_nonneg xs nh) (nonneg x (by simp)) k
      have a : 0≤((k : Rat)+1)*x := Rat.mul_nonneg
        (by have := Rat.natCast_nonneg (a:=k); grind only) (nonneg x (by simp))
      have K := Rat.mul_le_mul_of_nonneg_left J a
      rw [Rat.add_comm xs.sum x] at P
      simp only [List.sum_cons,elementary,factorial,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at I ⊢
      grind only

/-- Coefficient for exactly k marked coordinates, including each unmarked
coordinate's zero weight. -/
def coeff : List (Rat × Rat) → Nat → Rat
  | [],0 => 1
  | [],_+1 => 0
  | (z,_)::xs,0 => z*coeff xs 0
  | (z,w)::xs,k+1 => z*coeff xs (k+1)+w*coeff xs k

theorem coeff_exact (xs : List (Rat × Rat)) (pos : ∀ x∈xs,0<x.1) (k : Nat) :
    coeff xs k=(xs.map Prod.fst).prod*elementary (xs.map (fun x => x.2/x.1)) k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [coeff,elementary]
  | cons x xs ih =>
    obtain ⟨z,w⟩ := x
    have H := ih (fun q hq => pos q (by simp [hq]))
    have can := Rat.div_mul_cancel (a:=w) (Rat.ne_of_gt (pos (z,w) (by simp)))
    cases k with
    | zero =>
      rw [coeff,H 0]
      have base (v : List Rat) : elementary v 0=1 := by cases v <;> rfl
      simp [base,Rat.mul_one]
    | succ k =>
      simp only [coeff,List.map_cons,List.prod_cons,elementary,H]
      grind only

end CoveringSystems.BandSieve
