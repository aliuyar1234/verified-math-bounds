import DiffBases.CosineBounds
import DiffBases.Certificate.Bounds

namespace DiffBases.Certificate

open Real

private theorem dec_nonneg {z : ℤ} (h : 0 ≤ z) : 0 ≤ decode z := by
  unfold decode unit
  positivity

private theorem dec_nonneg_int {z : ℤ} (h : 0 ≤ decode z) : 0 ≤ z := by
  unfold decode unit at h
  have hh : (0 : ℝ) ≤ z := nonneg_of_mul_nonneg_left
    (show 0 ≤ (z:ℝ)*(1/100000000000000) by linarith) (by norm_num : (0:ℝ)<1/100000000000000)
  exact_mod_cast hh

private theorem dec_quot (a b : ℤ) (hb : 0 < b) : decode (a/b) ≤ decode a/(b:ℝ) := by
  have h := Int.ediv_mul_le a hb.ne'
  have hc : ((a/b:ℤ):ℝ)*b ≤ a := by exact_mod_cast h
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  apply (le_div_iff₀ hb').mpr
  unfold decode unit
  linarith

private theorem square_lower (z : ℤ) : decode (mul z z) ≤ (decode z)^2 := by
  simpa [sq] using mul_sound z z

private theorem square_upper (z : ℤ) : (decode z)^2 ≤ decode (mulUp z z) := by
  simpa [sq] using mulUp_sound z z

private theorem square_int_nonneg (z : ℤ) : 0 ≤ mul z z :=
  Int.ediv_nonneg (mul_self_nonneg z) (by decide)

theorem dist_sound (i : Inputs) {x : ℤ} (hx : 0 ≤ x) (hi : 0 ≤ i.angle)
    (hπ : decode i.angle * decode x ≤ π) :
    decode (dist i x) ≤ 1 - cos (decode i.angle * decode x) := by
  let z := mul i.angle x
  let v := mul z z
  let w := mulUp z z
  let w2 := mulUp w w
  have hz : 0 ≤ decode z := dec_nonneg (Int.ediv_nonneg (mul_nonneg hi hx) (by decide))
  have hv : 0 ≤ decode v := dec_nonneg (square_int_nonneg z)
  have hw : 0 ≤ decode w := (sq_nonneg _).trans (square_upper z)
  have hw2 : 0 ≤ decode w2 := (sq_nonneg _).trans (square_upper w)
  have hv2 : decode (mul v v) ≤ (decode z)^4 :=
    (square_lower v).trans (by simpa [←pow_mul] using pow_le_pow_left₀ hv (square_lower z) 2)
  have hv6 : decode (mul (mul v v) v) ≤ (decode z)^6 := by
    refine (mul_sound _ _).trans ?_
    have h := mul_le_mul hv2 (square_lower z) hv (by positivity)
    convert h using 1
    ring
  have hw4 : (decode z)^4 ≤ decode w2 :=
    (by simpa [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (square_upper z) 2 :
      (decode z)^4 ≤ (decode w)^2) |>.trans (square_upper w)
  have hw8 : (decode z)^8 ≤ decode (mulUp w2 w2) :=
    (by simpa [←pow_mul] using pow_le_pow_left₀ (by positivity) hw4 2 :
      (decode z)^8 ≤ (decode w2)^2) |>.trans (square_upper w2)
  have h24 := divUp_sound w2 (24*unit) (by decide)
  have h40320 := divUp_sound (mulUp w2 w2) (40320*unit) (by decide)
  norm_num [show decode (24*unit) = 24 by norm_num [decode,unit],
    show decode (40320*unit) = 40320 by norm_num [decode,unit]] at h24 h40320
  have he : decode (dist i x) =
      decode (v/2) - decode (divUp w2 (24*unit)) + decode (mul (mul v v) v/720) -
      decode (divUp (mulUp w2 w2) (40320*unit)) := by
    unfold decode
    change ((_ - _ + _ - _ : ℤ) : ℝ)/unit = _
    push_cast
    ring
  rw [he]
  have h2 := dec_quot v 2 (by decide)
  have h6 := dec_quot (mul (mul v v) v) 720 (by decide)
  norm_num only [Int.cast_ofNat] at h2 h6
  have hcos := cos_le_cos_of_nonneg_of_le_pi hz hπ (mul_sound i.angle x)
  linarith [square_lower z, Trig.cos_upper_eight (decode z)]

/-- Directed upper bound on the pair moment. The positive denominator is
required because fixed-point rounding can send a tiny distance to zero. -/
theorem moment_sound (i : Inputs) {x : ℤ} (hx : 0 ≤ x) (hm : 0 ≤ i.mass)
    (hd : 0 ≤ i.deficit) (ha : 0 ≤ i.angle) (hp : 0 < dist i (2*x))
    (hπ : decode i.angle*decode (2*x) ≤ π) :
    16*decode i.mass*(decode x)^3/3 +
      (2*decode x)^2*decode i.deficit/(1-cos (decode i.angle*(2*decode x))) ≤
        decode (moment i x) := by
  let r := 2*x
  have hx' := dec_nonneg hx
  have hm' := dec_nonneg hm
  have hd' := dec_nonneg hd
  have hr : decode r = 2*decode x := by unfold r decode; push_cast; ring
  have H := dist_sound i (x:=r) (by dsimp [r]; omega) ha hπ
  rw [hr] at H
  have hpos : 0 < decode (dist i r) := by
    unfold decode unit
    exact div_pos (by exact_mod_cast hp) (by norm_num)
  have h3 : (decode x)^3 ≤ decode (mulUp (mulUp x x) x) := by
    have H := mul_le_mul_of_nonneg_right (square_upper x) hx'
    rw [pow_succ]
    exact H.trans (mulUp_sound _ _)
  have h16 : decode (16*i.mass) = 16*decode i.mass := by unfold decode; push_cast; ring
  have hprod := (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16*decode i.mass)).trans
    (by simpa [h16] using mulUp_sound (16*i.mass) (mulUp (mulUp x x) x))
  have hbase := divUp_sound (mulUp (16*i.mass) (mulUp (mulUp x x) x)) (3*unit) (by decide)
  rw [show decode (3*unit) = 3 by norm_num [decode,unit]] at hbase
  have hnum := (mul_le_mul_of_nonneg_right (square_upper r) hd').trans
    (mulUp_sound (mulUp r r) i.deficit)
  rw [hr] at hnum
  have ht := (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hd') hpos H).trans
    ((div_le_div_of_nonneg_right hnum hpos.le).trans (divUp_sound _ _ hp))
  have he : decode (moment i x) =
      decode (divUp (mulUp (16*i.mass) (mulUp (mulUp x x) x)) (3*unit)) +
      decode (divUp (mulUp (mulUp r r) i.deficit) (dist i r)) := by
    unfold decode
    change ((_ + _ : ℤ):ℝ)/unit = _
    push_cast
    ring
  rw [he]
  linarith

end DiffBases.Certificate
