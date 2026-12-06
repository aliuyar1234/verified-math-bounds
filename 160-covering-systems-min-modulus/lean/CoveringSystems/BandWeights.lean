import CoveringSystems.BandEvents

namespace CoveringSystems.BandSieve
open DivisorModel PrimeStage

theorem size_atom (b : PrimeStage) {e : Nat} (he : e≤b.depth) :
    event (sizeLaw b) (fun d => decide (d=e+1))=((e+1 : Nat) : Rat)*Exponent.atom b.u (Fibre.cap b.δ) e := by
  rw [event,sizeLaw_mean,← Exponent.law_atom _ _ he,Rat.mul_comm,← mass_mul_right]
  apply mass_congr
  intro v; by_cases eq : v=e <;> simp [eq,flag,Rat.mul_comm]

theorem size_total (b : PrimeStage) : 1≤total (sizeLaw b) ∧ total (sizeLaw b)≤firstFactor b := by
  unfold total; rw [sizeLaw_mean]
  simp only [Rat.mul_one,Rat.natCast_add,Rat.natCast_ofNat]
  constructor
  · have h := mass_mono (law_positive b) (f:=fun _ => 1) (g:=fun v => (v:Rat)+1)
      (fun v => by have := Rat.natCast_nonneg (a:=v); grind only)
    rwa [Exponent.law_total] at h
  · simpa only [Rat.add_comm] using capped_mean b

private theorem skipped (u gap : Rat) (i k : Nat) :
    geometricRow u gap (fun _ => 0) 1 i k = u^k*((i+k : Nat)+2+gap) := by
  induction k generalizing i with
  | zero => simp [geometricRow,Rat.one_mul]
  | succ k ih =>
    rw [geometricRow,ih,Rat.pow_succ]
    simp only [Rat.mul_zero,Rat.zero_add,Rat.natCast_add,Rat.natCast_ofNat]; grind only

/-- Size-weighted upper tail when all multipliers through k+1 are removed. -/
theorem size_tail (b : PrimeStage) {k : Nat} (hk : k≤b.depth) :
    event (sizeLaw b) (fun d => decide (k+2≤d)) ≤
      Fibre.cap b.δ*b.u^(k+1)*((k : Rat)+2+inverseGap b) := by
  let f (e : Nat) := ((e+1 : Nat):Rat)*flag (decide (k+2≤e+1))
  have bound := geometricRow_bound b f (fun _ => 0) (slope:=1) (by decide)
    (fun v => by
      change ((v+1 : Nat):Rat)*flag _ ≤ _
      by_cases h : k+2≤v+1
      · simp [flag,h,Rat.natCast_add]
      · simp [flag,h,Rat.mul_zero]; have := Rat.natCast_nonneg (a:=v); grind only) 0 k b.depth hk
    (by
      intro v _ hi
      have h : ¬ k+1≤v := by omega
      simp [f,h,flag,Rat.mul_zero])
  rw [skipped] at bound
  simp only [Nat.zero_add] at bound
  have B := Rat.mul_le_mul_of_nonneg_left bound (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos))
  rw [event,sizeLaw_mean]
  change mass _ f ≤ _
  rw [Exponent.law_mean]
  have z : f 0=0 := by simp [f,flag,Rat.mul_zero]
  rw [z,Rat.mul_zero,Rat.zero_add,Rat.pow_succ]; grind only

end CoveringSystems.BandSieve
