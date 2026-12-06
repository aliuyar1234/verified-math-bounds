import CoveringSystems.MomentPrefix
import CoveringSystems.Legendre

namespace CoveringSystems.R4
open DivisorModel PrimeStage

def between (lo hi H : Nat) := (List.range' (lo+1) (hi-lo)).filterMap (Schedule.entry H caps)

theorem split_prefix {lo hi : Nat} (h : lo ≤ hi) (H : Nat) :
    finiteStages hi H = finiteStages lo H ++ between lo hi H := by
  unfold finiteStages between
  rw [← List.filterMap_append,List.range_eq_range' (n := lo+1),List.range_eq_range' (n := hi+1)]
  have he := List.range'_append (s := 0) (m := lo+1) (n := hi-lo) (step := 1)
  simp only [Nat.one_mul,Nat.zero_add,show lo+1+(hi-lo)=hi+1 by omega] at he
  rw [he]

private theorem moment_at (b : PrimeStage) {a : Nat} (ha : 100003 ≤ a) (hp : a < b.prime) :
    momentFactor b ≤ 1 + 141/(10*(a : Rat)) := by
  let t := (b.prime : Rat)-1
  have ht := Rat.natCast_lt_natCast.mpr hp
  have ha0 := Rat.natCast_le_natCast.mpr ha
  have lower : (a : Rat) ≤ t := by
    have := Rat.natCast_le_natCast.mpr (show a+1 ≤ b.prime from hp)
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at this; dsimp [t]; grind only
  have hc : Fibre.cap b.δ ≤ 2 := by
    have h := Fibre.cap_cancel b.delta_lt
    have hh := Rat.mul_le_mul_of_nonneg_right b.δHalf (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind only
  have htv : t*inverseGap b=1 := Rat.mul_inv_cancel _ (by dsimp [t]; grind)
  have he := Moment.large_prime_growth (show 1000 ≤ t by grind) (Rat.le_of_lt (inverseGap_pos b)) htv hc
  have h0 := Rat.mul_le_mul_of_nonneg_left (momentFactor_bound b) (show 0 ≤ 10*t by grind)
  have hr : 141/(10*(a : Rat))*(10*(a : Rat))=141 := Rat.div_mul_cancel (by grind)
  have hpos : 0 < 10*(a : Rat) := by grind
  apply Rat.le_of_mul_le_mul_right (c := 10*(a : Rat)) _ hpos
  by_cases hm : 0 ≤ momentFactor b-1
  · have hh := Rat.mul_le_mul_of_nonneg_right lower hm; grind only
  · have hh := Rat.mul_nonneg (Rat.le_of_lt hpos) (show 0 ≤ 1-momentFactor b by grind); grind only

private theorem powers_by_base {x y : Rat} (h : x ≤ y) (hx : 0 ≤ x) (e : Nat) : x^e ≤ y^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h0 := Rat.mul_le_mul_of_nonneg_right ih hx
    have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := e) (Rat.le_trans hx h))
    simp only [Rat.pow_succ]; grind only

private theorem powers_by_count {x : Rat} (hx : 1 ≤ x) {a b : Nat} (h : a ≤ b) : x^a ≤ x^b := by
  induction b with
  | zero => have ha : a=0 := by omega
            rw [ha]; exact Rat.le_refl
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]; exact Rat.le_refl
    · have h1 := ih (by omega)
      have hh := Rat.mul_le_mul_of_nonneg_left hx (Rat.pow_nonneg (n := b) (by grind : 0 ≤ x))
      rw [Rat.pow_succ]; grind only

private theorem bernoulli_upper {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    (1+x)^n*(1-(n : Rat)*x) ≤ 1 := by
  induction n with
  | zero => simp; grind only
  | succ n ih =>
    have ht := Rat.mul_nonneg (Rat.pow_nonneg (n := n) (show 0 ≤ 1+x by grind)) (Rat.mul_nonneg (show 0 ≤ (n : Rat)+1 by have := Rat.natCast_nonneg (a := n); grind) (Rat.pow_nonneg (n := 2) hx))
    simp only [Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]; grind only

private theorem pow_sum (r : Rat) (a b : Nat) : r^(a+b)=r^a*r^b := by
  induction b with
  | zero => simp [Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

private theorem prod_concat (xs ys : List Rat) : (xs++ys).prod=xs.prod*ys.prod := by
  induction xs with
  | nil => simp [Rat.one_mul]
  | cons x xs ih => simp only [List.cons_append,List.prod_cons,ih,Rat.mul_assoc]

private theorem block_power {x : Rat} (hx : 0 ≤ x) (n m : Nat) (count : n ≤ 16*m)
    (small : 0 < 1-(m : Rat)*x) : (1+x)^n ≤ ((1-(m : Rat)*x)⁻¹)^16 := by
  have hh := bernoulli_upper hx m
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt small)
  have h1 := Rat.le_of_mul_le_mul_right (c := 1-(m : Rat)*x) (Rat.le_trans hh (by rw [inv]; exact Rat.le_refl)) small
  have hp := powers_by_base h1 (Rat.pow_nonneg (n := m) (show 0 ≤ 1+x by grind)) 16
  have he : ∀ k : Nat, (1+x)^(m*k) = ((1+x)^m)^k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,pow_sum,ih,Rat.pow_succ]
  rw [← he] at hp
  exact Rat.le_trans (powers_by_count (show 1 ≤ 1+x by grind) (by simpa [Nat.mul_comm] using count)) hp

private theorem product_constant (bs : List PrimeStage) {U : Rat} (hu : 0 ≤ U) (cap : ∀ b ∈ bs, momentFactor b ≤ U) :
    (bs.map momentFactor).prod ≤ U^bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h1 := Rat.mul_le_mul_of_nonneg_left (ih (fun q hq => cap q (by simp [hq]))) (factor_nonneg b)
    have h2 := Rat.mul_le_mul_of_nonneg_right (cap b (by simp)) (Rat.pow_nonneg (n := bs.length) hu)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ]; grind only

/-- A block of known cardinality advances the third moment with only rational arithmetic.
The sixteen equal-size groups can be padded with factors of one. -/
theorem moment_band {lo hi m U V : Nat} (H : Nat) (hl : 100003 ≤ lo) (hhi : lo ≤ hi)
    {i j : Nat} (hlo : PrimeCount.pi lo=i) (hup : PrimeCount.pi hi=j) (count : j-i ≤ 16*m)
    (small : 0 < 1-(m : Rat)*(141/(10*(lo : Rat))))
    (numeric : (U : Rat)*((1-(m : Rat)*(141/(10*(lo : Rat))))⁻¹)^16 ≤ (V : Rat))
    (enter : (1024 : Rat)*((finiteStages lo H).map momentFactor).prod ≤ (U : Rat)) :
    (1024 : Rat)*((finiteStages hi H).map momentFactor).prod ≤ (V : Rat) := by
  let bs := between lo hi H
  have he := split_prefix hhi H
  have hn := congrArg List.length he
  rw [List.length_append,PrimeCount.finiteStage_count,PrimeCount.finiteStage_count,hlo,hup] at hn
  have hb (b) (h : b ∈ bs) : lo < b.prime := by
    obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp h
    obtain ⟨hs,_⟩ := List.mem_range'_1.mp hp
    rw [(entry_info he).1]; omega
  let x := 141/(10*(lo : Rat))
  have hx : 0 ≤ x := by
    have h0 := Rat.natCast_le_natCast.mpr hl
    have hpos : 0 < 10*(lo : Rat) := by grind
    exact Rat.mul_nonneg (by decide : (0 : Rat) ≤ 141) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
  have cap := product_constant bs (U := 1+x) (by grind) (fun b h => moment_at b hl (hb b h))
  have bound := Rat.le_trans cap (block_power hx bs.length m (by dsimp [bs]; omega) small)
  have h1 := Rat.mul_le_mul_of_nonneg_right enter (product_nonneg bs)
  have h2 := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a := U))
  rw [he,List.map_append,prod_concat]
  dsimp only [bs,x] at *; grind only

end CoveringSystems.R4
