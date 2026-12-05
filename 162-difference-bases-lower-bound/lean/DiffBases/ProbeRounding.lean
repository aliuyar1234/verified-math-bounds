import DiffBases.PhysicalArc
import DiffBases.ProbeWindow
import DiffBases.SeedState

open Real MeasureTheory

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem fixed_mono : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem squareLower (a : ℤ) : decode (mul a a) ≤ (decode a)^2 := by simpa [sq] using mul_sound a a
private theorem squareUpper (a : ℤ) : (decode a)^2 ≤ decode (mulUp a a) := by simpa [sq] using mulUp_sound a a

/-- Outward-rounded widths and inward-rounded multipliers are in the
directions required by the two consecutive reflected convolution tests. -/
theorem convolution_parameters (r a v : ℤ) {A V : ℝ} (_hr : 0 < r) (ha : 0 ≤ a)
    (hA : decode a ≤ A) (hv : 0 ≤ V) (hV : V ≤ decode v) :
    let ρ := sqrtUp (mulUp r r+v)
    let e := div (mul a (mul r r)) (mulUp ρ ρ)
    0 < decode ρ ∧ (decode r)^2+V ≤ (decode ρ)^2 ∧ decode e ≤ A*(decode r)^2/(decode ρ)^2 := by
  let ρ := sqrtUp (mulUp r r+v)
  have he : decode (mulUp r r+v)=decode (mulUp r r)+decode v := by unfold decode; push_cast; ring
  have hn : 0 ≤ decode (mulUp r r+v) := by rw [he]; linarith [squareUpper r,sq_nonneg (decode r)]
  have H := sqrtUp_sound _ ((decoded_nonneg_iff _).mp hn)
  have hρ : 0 < decode ρ := (sqrt_nonneg _).trans_lt H
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) H.le 2
  rw [Real.sq_sqrt hn,he] at hs
  have heq : 0 < mulUp ρ ρ := (decoded_pos_iff _).mp ((sq_pos_of_pos hρ).trans_le (squareUpper ρ))
  have ha' := (decoded_nonneg_iff _).mpr ha
  have hA' := ha'.trans hA
  have hN := (mul_sound a (mul r r)).trans ((mul_le_mul_of_nonneg_left (squareLower r) ha').trans
    (mul_le_mul_of_nonneg_right hA (sq_nonneg _)))
  refine ⟨hρ,by linarith [squareUpper r],(div_sound _ _ heq).trans ?_⟩
  exact (div_le_div_of_nonneg_right hN ((sq_nonneg _).trans (squareUpper ρ))).trans
    (div_le_div_of_nonneg_left (mul_nonneg hA' (sq_nonneg _)) (sq_pos_of_pos hρ) (squareUpper ρ))

/-- The parameter used in interpolation is rounded down. The coefficient
on the smaller-radius potential is therefore allowed to decrease. -/
theorem interpolation_round (r t upper p cap : ℤ) {Y P A : ℝ} (ht : 0 < t)
    (hY : Y ≤ decode upper) (hp : P ≤ decode p) (hA : A ≤ decode cap) (hPA : P ≤ A)
    (hr : (decode r)^2 ≤ (decode t)^2)
    (hinterp : Y ≤ (decode r)^2/(decode t)^2*P+(1-(decode r)^2/(decode t)^2)*A) :
    let lam := div (mul r r) (mulUp t t)
    Y ≤ decode (min upper (mulUp lam (min p cap)+mulUp (unit-lam) cap)) := by
  let lam := div (mul r r) (mulUp t t)
  let ratio := (decode r)^2/(decode t)^2
  have ht' := (decoded_pos_iff _).mpr ht
  have hden := (sq_pos_of_pos ht').trans_le (squareUpper t)
  have hratio : decode lam ≤ ratio := (div_sound _ _ ((decoded_pos_iff _).mp hden)).trans
    ((div_le_div_of_nonneg_right (squareLower r) hden.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht') (squareUpper t)))
  have hlam0 : 0 ≤ decode lam := (decoded_nonneg_iff _).mpr
    (Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_self_nonneg r) (by decide)) (by decide : 0 ≤ unit)) ((decoded_pos_iff _).mp hden).le)
  have h1 : ratio ≤ 1 := (div_le_one (sq_pos_of_pos ht')).mpr hr
  have hm := mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hPA)
  have hmin : P ≤ decode (min p cap) := by rw [fixed_mono.map_min]; exact le_min hp (hPA.trans hA)
  have f1 := (mul_le_mul_of_nonneg_left hmin hlam0).trans (mulUp_sound lam (min p cap))
  have f2 := (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (hratio.trans h1))).trans
    (by simpa only [fixed_sub,dunit] using mulUp_sound (unit-lam) cap)
  change Y ≤ decode (min upper (mulUp lam (min p cap)+mulUp (unit-lam) cap))
  rw [fixed_mono.map_min]
  apply le_min hY
  have add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
  rw [add]
  change Y ≤ ratio*P+(1-ratio)*A at hinterp
  linarith

theorem tail_step_sound (r t g v : ℤ) {V : ℝ} (ht : 0 < t) (hg : 0 < mul g g)
    (hv : 0 ≤ V) (hV : V ≤ decode v) :
    window (decode t) (decode r-decode g)+V/(decode g)^2 ≤
      decode (max 0 (unit-div (mul (r-g) (r-g)) (mulUp t t))+divUp v (mul g g)) := by
  have hden := (sq_pos_of_pos ((decoded_pos_iff _).mpr ht)).trans_le (squareUpper t)
  have hden' := (decoded_pos_iff _).mpr hg
  have hs := (div_sound (mul (r-g) (r-g)) (mulUp t t) ((decoded_pos_iff _).mp hden)).trans
    ((div_le_div_of_nonneg_right (squareLower (r-g)) hden.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ((decoded_pos_iff _).mpr ht)) (squareUpper t)))
  rw [fixed_sub] at hs
  have hl := (div_le_div_of_nonneg_left hv hden' (squareLower g)).trans
    ((div_le_div_of_nonneg_right hV hden'.le).trans (divUp_sound _ _ hg))
  have add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
  rw [add,fixed_mono.map_max,fixed_sub,dunit,show decode 0=0 by norm_num [decode]]
  exact add_le_add (max_le_max_left 0 (sub_le_sub_left hs _)) hl

end DiffBases.Certificate
