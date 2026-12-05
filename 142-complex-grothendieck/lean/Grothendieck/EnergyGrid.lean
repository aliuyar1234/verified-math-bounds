import Grothendieck.ProjectionError
import Grothendieck.PackedMatrix

namespace Grothendieck.Harmonic

def energyGrid : ℕ := 2^100

def cellNumerator (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ) (u v : ℕ) : ℤ :=
  ∑ i : Fin 96, ∑ j : Fin 96, lookup directionTable s i.val j.val k.val *
    Radial.columnDigit (left i) u * Radial.columnDigit (right j) v

def quantizedEnergy (A : ℤ) (u m v h : ℕ) : ℕ :=
  (A.natAbs^2 * Radial.orderScale u m^2 * Radial.orderScale v h^2 * energyGrid) /
    ((denominator * Radial.shortGrid^2)^2 * (u+1).ascFactorial m * (v+1).ascFactorial h)

private theorem weight_nonneg (u m : ℕ) : (0:ℝ)≤orderWeight u m := by
  simp only [orderWeight,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  positivity

private theorem weight_le (u m : ℕ) : (orderWeight u m:ℝ)≤1 := by
  let d := (u+1).ascFactorial m
  have hd : 0<d := Nat.ascFactorial_pos u m
  have hh : Radial.orderScale u m^2≤d := by
    change (2^d.log2.div2)^2≤d
    rw [← pow_mul,Nat.div2_val]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self d.log2 2)).trans (Nat.log2_self_le hd.ne')
  simp only [orderWeight,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  apply (div_le_one (by exact_mod_cast hd)).2
  exact_mod_cast hh

private theorem energy_round (A : ℤ) (u m v h : ℕ) :
    let M : ℝ := (A:ℝ)/((denominator:ℝ)*Radial.shortGrid^2)
    |(orderWeight u m:ℝ)*(orderWeight v h:ℝ)*M^2-(quantizedEnergy A u m v h:ℝ)/energyGrid|≤1/(energyGrid:ℝ) := by
  let p := A.natAbs^2 * Radial.orderScale u m^2 * Radial.orderScale v h^2 * energyGrid
  let q := (denominator * Radial.shortGrid^2)^2 * (u+1).ascFactorial m * (v+1).ascFactorial h
  have hq : 0<q := by
    exact Nat.mul_pos (Nat.mul_pos (by decide +kernel) (Nat.ascFactorial_pos _ _)) (Nat.ascFactorial_pos _ _)
  have he : (orderWeight u m:ℝ)*(orderWeight v h:ℝ)*((A:ℝ)/((denominator:ℝ)*Radial.shortGrid^2))^2 =
      ((p:ℝ)/q)/(energyGrid:ℝ) := by
    dsimp [p,q,orderWeight]
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    have hg : (energyGrid:ℝ)≠0 := by norm_num [energyGrid]
    field_simp
  dsimp only
  rw [he,← sub_div,abs_div,show |(energyGrid:ℝ)|=energyGrid from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |(p:ℝ)/q-(↑(p/q):ℝ)|≤1
  rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
  have hh : (p:ℝ)<(q:ℝ)*((↑(p/q):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ p hq
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have h' := (div_lt_iff₀ hq').2 (hh.trans_eq (mul_comm ..))
  linarith

private theorem cellNumerator_eq (s : Array ℤ) (k : Fin 97) (L R : Fin 96 → ℕ) (u v : ℕ) :
    (cellNumerator s k L R u v:ℝ)/((denominator:ℝ)*Radial.shortGrid^2) =
    ∑ i : Fin 96, ∑ j : Fin 96, (coefficient s i j k:ℝ)*
      ((Radial.columnDigit (L i) u:ℝ)/Radial.shortGrid)*((Radial.columnDigit (R j) v:ℝ)/Radial.shortGrid) := by
  simp only [cellNumerator,Int.cast_sum,Finset.sum_div,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← lookup_coefficient]
  push_cast
  ring

theorem quantizedEnergy_error (s : Array ℤ) (k : Fin 97) (u m v h : ℕ) (L R : Fin 96 → ℕ)
    (hx : ∀ i, (GridBox.mk (Radial.columnDigit (L i) u-1) (Radial.columnDigit (L i) u+2)).Contains
      Radial.shortGrid (normCell i u m))
    (hy : ∀ j, (GridBox.mk (Radial.columnDigit (R j) v-1) (Radial.columnDigit (R j) v+2)).Contains
      Radial.shortGrid (normCell j v h)) :
    let A := cellNumerator s k L R u v
    |(orderWeight u m:ℝ)*(orderWeight v h:ℝ)*(normProjection s k u m v h)^2-
      (quantizedEnergy A u m v h:ℝ)/energyGrid|≤2/10^18 := by
  intro A
  let M := (A:ℝ)/((denominator:ℝ)*Radial.shortGrid^2)
  have he := projection_square_error s k u m v h L R hx hy
  dsimp only at he
  rw [← cellNumerator_eq] at he
  have hs : |(normProjection s k u m v h)^2-M^2|≤1/10^18 := he
  let w := (orderWeight u m:ℝ)*(orderWeight v h:ℝ)
  have hw : 0≤w := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hw' : w≤1 := (mul_le_of_le_one_left (weight_nonneg v h) (weight_le u m)).trans (weight_le v h)
  have hh : |w*(normProjection s k u m v h)^2-w*M^2|≤1/10^18 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans hs
  have hr := energy_round A u m v h
  change |w*(normProjection s k u m v h)^2-_|≤_
  apply (abs_sub_le _ (w*M^2) _).trans
  exact (add_le_add hh hr).trans (by norm_num [energyGrid])

end Grothendieck.Harmonic
