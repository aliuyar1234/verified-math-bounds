import CoveringSystems.DivisorModel
import CoveringSystems.Rough

namespace CoveringSystems.Geometric
open PrimeStage DivisorModel

/-- Total probability of all admissible positive exponents up to the finite depth. -/
def finite (K d p : Nat) (u : Rat) (n : Nat) :=
  (((List.finRange n).filter (fun e => K ≤ d*p^(e.val+1))).map (fun e => u^(e.val+1))).sum

private theorem shift_terms {n : Nat} (xs : List (Fin n)) (K d p : Nat) (u : Rat) :
    ((((xs.map Fin.succ).filter (fun e => K ≤ d*p^(e.val+1))).map (fun e => u^(e.val+1))).sum) =
      u * (((xs.filter (fun e => K ≤ (d*p)*p^(e.val+1))).map (fun e => u^(e.val+1))).sum) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have he : d*p^(e.succ.val+1) = (d*p)*p^(e.val+1) := by
      change d*p^((e.val+1)+1) = _; rw [Nat.pow_succ]; ac_rfl
    have hp : u^(e.succ.val+1) = u^(e.val+1)*u := Rat.pow_succ ..
    simp only [List.map_cons,List.filter_cons,he]
    by_cases h : K ≤ (d*p)*p^(e.val+1)
    · simp only [decide_eq_true h,ite_true,List.map_cons,List.sum_cons,ih,hp]; grind only
    · simp only [decide_eq_false h, Bool.false_eq_true,ite_false,ih]

theorem finite_step (K d p : Nat) (u : Rat) (n : Nat) : finite K d p u (n+1) =
    u*((if K ≤ d*p then 1 else 0)+finite K (d*p) p u n) := by
  unfold finite
  rw [List.finRange_succ]
  by_cases h : K ≤ d*p <;> simp [h,shift_terms] <;> grind only

/-- A nonnegative geometric majorant works for every finite prime-power depth. -/
theorem finite_le {K p : Nat} {u : Rat} (hu : 0 ≤ u) (hp : 0 < p) (f : Nat → Rat)
    (hn : ∀ d, 0 < d → 0 ≤ f d)
    (step : ∀ d, 0 < d → u*((if K ≤ d*p then 1 else 0)+f (d*p)) ≤ f d)
    {d : Nat} (hd : 0 < d) (n : Nat) : finite K d p u n ≤ f d := by
  induction n generalizing d with
  | zero => exact hn d hd
  | succ n ih =>
    rw [finite_step]
    have h := Rat.mul_le_mul_of_nonneg_left (ih (Nat.mul_pos hd hp)) hu
    have hstep := step d hd
    grind only

theorem rough_step_nat {d p : Nat} (hd : 0 < d) (hp : 29 ≤ p) :
    p*Rough.column p d = (if 13225 ≤ d*p then Rough.den p else 0)+Rough.column p (d*p) := by
  have h3 := Nat.mul_le_mul (show 1 ≤ d from hd) (Nat.pow_le_pow_left hp 3)
  have he : (d*p)*p^2 = d*p^3 := by rw [Nat.pow_succ p 2]; ac_rfl
  have hlarge : 13225 ≤ (d*p)*p^2 := by rw [he]; omega
  have he2 : d*p*p = d*p^2 := by rw [Nat.pow_two,Nat.mul_assoc]
  have hm : d*p ≤ d*p^2 := by
    rw [← he2]; have := Nat.mul_le_mul_left (d*p) (show 1 ≤ p by omega); omega
  have hadd : p-1+1 = p := by omega
  have hden : Rough.den p + p^2 = p*p^2 := by
    unfold Rough.den; rw [← Nat.add_one_mul,hadd]
  by_cases h1 : 13225 ≤ d*p <;> by_cases h2 : 13225 ≤ d*p^2 <;>
    first | omega | (simp only [Rough.column,Rough.cutoff,ite_eq_left, *] <;> grind only)

theorem normalize {p u D inv x y c : Rat} (h : p*u=1) (hD : D*inv=1)
    (eq : p*x = c*D+y) : u*(c+y*inv) = x*inv := by
  calc
    u*(c+y*inv) = u*((c*D+y)*inv) := by grind only
    _ = u*((p*x)*inv) := by rw [eq]
    _ = x*inv := by grind only

/-- The divisor-count formula from the numerical bank majorizes every finite-period charge. -/
theorem rough_load_le (b : PrimeStage) (hp : 29 ≤ b.prime) {d : Nat} (hd : 0 < d) :
    localLoad 13225 d b ≤ (Rough.column b.prime d : Rat) / (Rough.den b.prime : Rat) := by
  let p := b.prime
  let D : Rat := Rough.den p
  have hP : ((p : Nat) : Rat)*b.u=1 := Rat.mul_inv_cancel _ (by simp; dsimp [p]; omega)
  have hD : 0 < D := Rat.natCast_pos.mpr (Nat.mul_pos (by dsimp [p]; omega) (Nat.pow_pos (by dsimp [p]; omega)))
  have hDin := Rat.le_of_lt (Rat.inv_pos.mpr hD)
  apply finite_le (p := p) (Rat.le_of_lt b.u_pos) (by dsimp [p]; omega)
    (fun z => (Rough.column p z : Rat)/D) (fun z _ => Rat.mul_nonneg Rat.natCast_nonneg hDin) _ hd (b.depth+1)
  intro x hx
  have hh := congrArg (fun z : Nat => (z : Rat)) (rough_step_nat hx hp)
  change _ ≤ (Rough.column p x : Rat)/D
  by_cases he : 13225 ≤ x*p
  · change 13225 ≤ x*b.prime at he
    simp only [ite_eq_left he,Rat.natCast_mul,Rat.natCast_add] at hh
    change (p : Rat)*(Rough.column p x : Rat) = D + (Rough.column p (x*p) : Rat) at hh
    rw [ite_eq_left he]
    rw [Rat.div_def, Rat.div_def, normalize hP (Rat.mul_inv_cancel _ (Rat.ne_of_gt hD)) (by simpa using hh)]
    exact Rat.le_refl
  · change ¬13225 ≤ x*b.prime at he
    simp only [ite_eq_right he,Nat.zero_add,Rat.natCast_mul] at hh
    change (p : Rat)*(Rough.column p x : Rat) = (Rough.column p (x*p) : Rat) at hh
    rw [ite_eq_right he, Rat.div_def, Rat.div_def, normalize hP (Rat.mul_inv_cancel _ (Rat.ne_of_gt hD)) (by simpa [Rat.zero_add] using hh)]
    exact Rat.le_refl

end CoveringSystems.Geometric
