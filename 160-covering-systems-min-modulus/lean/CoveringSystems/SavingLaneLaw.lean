import CoveringSystems.SavingLaneCharge

namespace CoveringSystems.SavingLedger.PackedLanes.Law
open Arithmetic RoughStage

private theorem pack_zero (n : Nat) : pack 256 n (fun _=>0)=0 := by
  simpa only [Nat.zero_mul] using encode_mul (2^256) n 0 (fun _=>0)

/-- The numerators used in positive-exponent averages and in replies fit in
96 bits. A denominator above that range makes every quotient vanish. -/
def quotient (n d x : Nat) :=
  if d=0 ∨ 2^96≤d then 0 else divideConstant 255 n 128 96 d x

theorem quotient_eq {n d : Nat} {f : Nat → Nat} (small : ∀ i, i<n → f i<2^96) :
    quotient n d (pack 256 n f) = pack 256 n (fun i => f i/d) := by
  unfold quotient; split
  · rename_i tiny; rw [←pack_zero n]; apply encode_eq; intro i hi
    rcases tiny with rfl|large
    · simp
    · exact (Nat.div_eq_of_lt (by have := small i hi; omega)).symm
  · rename_i active; have pos : 0<d := by omega
    have frac : 2^128/d ≤ 2^128 := Nat.div_le_self ..
    have numerator (i : Nat) (hi : i<n) : (2^128/d)*f i < 2^224 := by
      have := Nat.mul_le_mul_right (f i) frac
      have B := Nat.mul_lt_mul_of_pos_left (small i hi) (by decide : 0<2^128)
      omega
    have lo (i : Nat) (hi : i<n) : (2^128/d)*f i / 2^128 < 2^96 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := numerator i hi; omega)
    apply divideConstant_pack pos (by decide) (fun i hi => by have := small i hi; omega)
      (fun i hi => by have := small i hi;omega) (fun i hi => by have := numerator i hi;omega) lo
    intro i hi
    have low := Nat.mul_le_mul_left d (show (2^128/d)*f i /2^128+1 ≤ 2^96 by have := lo i hi; omega)
    have upper := Nat.mul_le_mul_right (2^96) (show d≤2^96 by omega)
    omega

private theorem avg_lt {p x y : Nat} (pos : 0<p) (a : x<2^80) (b : y<2^80) :
    ((p-1)*x+y)/p<2^80 := by
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  have W := Nat.mul_le_mul_left (p-1) (Nat.le_of_lt a)
  have R := Nat.sub_mul p 1 (2^80)
  have size := Nat.mul_le_mul_right (2^80) pos
  simp only [Nat.one_mul] at R size
  rw [Nat.mul_comm (2^80) p]; omega

theorem positive_bounded {p} (pos : 0<p) (k start : Nat) (f : Nat → Nat) (bound : ∀ i, f i<2^80) :
    positives p f start k<2^80 := by
  induction k generalizing start with
  | zero => change 0<2^80; decide
  | succ k ih => exact avg_lt pos (bound _) (ih _)

def positive (n p : Nat) (child : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => quotient n p ((p-1)*child (i+1)+positive n p child (i+1) k)

theorem positive_eq {n p : Nat} (child : Nat → Nat → Nat) (pos : 0<p) (small : p<2^16)
    (bounded : ∀ e i, i<n → child e i<2^80) (start k : Nat) :
    positive n p (fun e => pack 256 n (child e)) start k =
      pack 256 n (fun i => positives p (fun e => child e i) start k) := by
  induction k generalizing start with
  | zero => exact (pack_zero n).symm
  | succ k ih =>
    rw [positive,ih,←encode_mul,←encode_add]; apply quotient_eq
    intro i hi
    have after := positive_bounded pos k (start+1) _ (fun e => bounded e i hi)
    have first := Nat.mul_le_mul_left (p-1) (Nat.le_of_lt (bounded (start+1) i hi))
    have cap := Nat.mul_le_mul_right (2^80) (show p-1≤2^16-1 by omega)
    omega

private theorem sum_pack {n : Nat} (terms : List Nat) (f : Nat → Nat → Nat) :
    (terms.map (fun k => pack 256 n (f k))).sum=pack 256 n (fun i => (terms.map (fun k => f k i)).sum) := by
  induction terms with
  | nil => exact (pack_zero n).symm
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih,←encode_add]

def response (n p : Nat) (columns : Nat → Nat) :=
  ((List.range 8).map (fun i => quotient n (p^(i+1)) (columns (min i 2)))).sum

theorem response_eq {n p : Nat} (f : Nat → Nat → Nat) (bounded : ∀ j i, i<n → f j i<2^96) :
    response n p (fun j => pack 256 n (f j)) = pack 256 n (fun i => replyWord p (fun j => f j i)) := by
  unfold response replyWord
  have atTerm (j : Nat) := quotient_eq (d:=p^(j+1)) (bounded (min j 2))
  simp only [atTerm]; exact sum_pack _ _

/-- Fixed full-cap weights are shared by all rows at a prime. -/
def mixture (n p a k : Nat) (child : Nat → Nat) := slice 256 n 54 105
  (((List.range k).map (fun e => FixedLaw.probability p a e*child e)).sum)

theorem mixture_eq {n p a k : Nat} (child : Nat → Nat → Nat)
    (bounded : ∀ i, i<n → ((List.range k).map (fun e => FixedLaw.probability p a e*child e i)).sum<2^159) :
    mixture n p a k (fun e => pack 256 n (child e)) =
      pack 256 n (fun i => FixedLaw.lower p a k (fun e => child e i)) := by
  unfold mixture FixedLaw.lower
  simp only [←encode_mul]
  rw [sum_pack, slice_pack (by decide) (by decide) (fun i hi => Nat.lt_trans (bounded i hi) (by decide))]
  apply encode_eq; intro i hi
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := bounded i hi;omega)

end CoveringSystems.SavingLedger.PackedLanes.Law
