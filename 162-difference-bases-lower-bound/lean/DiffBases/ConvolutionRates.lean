import DiffBases.PhysicalArc

namespace DiffBases.Certificate

def grownWidth (s v : ℤ) := sqrtUp (mulUp s s+v)

def convolutionFactor (a t ρ : ℤ) := div (mul a (mul t t)) (mulUp ρ ρ)

def baselineRate (i : Inputs) (t e : ℤ) := divUp (mulUp (4*i.factor*i.mass) t) (3*e)

def remoteRate (i : Inputs) (η e low : ℤ) :=
  divUp (divUp (mulUp (4*i.factor*i.mass) η) (3*unit)+divUp i.deficit (dist i (low-η))) e

private theorem scaled (n z : ℤ) : decode (n*z)=(n:ℝ)*decode z := by unfold decode; push_cast; ring
private theorem dadd (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem dthree : decode (3*unit)=3 := by norm_num [decode,unit]

private theorem baseline_numerator (i : Inputs) (t : ℤ) {m : ℝ} (hn : 0 ≤ i.factor)
    (ht : 0 ≤ t) (hm : m ≤ decode i.mass) :
    4*i.factor*m*decode t ≤ decode (mulUp (4*i.factor*i.mass) t) := by
  have H := mulUp_sound (4*i.factor*i.mass) t
  rw [scaled (4*i.factor) i.mass] at H
  push_cast at H
  have hfac : (0:ℝ) ≤ 4*i.factor := by exact mul_nonneg (by norm_num) (by exact_mod_cast hn)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hfac) ((decoded_nonneg_iff _).mpr ht)).trans H

theorem baseline_rate_sound (i : Inputs) (t e : ℤ) {m : ℝ} (hn : 0 ≤ i.factor)
    (ht : 0 ≤ t) (he : 0 < e) (hm : m ≤ decode i.mass) :
    4*i.factor*m*decode t/(3*decode e) ≤ decode (baselineRate i t e) := by
  have H := divUp_sound (mulUp (4*i.factor*i.mass) t) (3*e) (by omega)
  rw [scaled] at H
  norm_num only [Int.cast_ofNat] at H
  exact (div_le_div_of_nonneg_right (baseline_numerator i t hn ht hm)
    (mul_nonneg (by norm_num) ((decoded_nonneg_iff _).mpr he.le))).trans H

theorem remote_rate_sound (i : Inputs) (η e low : ℤ) {m : ℝ} (hn : 0 ≤ i.factor)
    (hη : 0 ≤ η) (he : 0 < e) (hm : m ≤ decode i.mass) (hD : 0 < dist i (low-η)) :
    (4*i.factor*m*decode η/3+decode i.deficit/decode (dist i (low-η)))/decode e ≤ decode (remoteRate i η e low) := by
  have hb := (div_le_div_of_nonneg_right (baseline_numerator i η hn hη hm) (by norm_num : (0:ℝ)≤3)).trans
    (by simpa only [dthree] using divUp_sound (mulUp (4*i.factor*i.mass) η) (3*unit) (by decide))
  have hd := divUp_sound i.deficit (dist i (low-η)) hD
  have H := divUp_sound (divUp (mulUp (4*i.factor*i.mass) η) (3*unit)+divUp i.deficit (dist i (low-η))) e he
  rw [dadd] at H
  exact (div_le_div_of_nonneg_right (add_le_add hb hd) ((decoded_nonneg_iff _).mpr he.le)).trans H

theorem rounded_half (h : ℤ) : decode h/2 ≤ decode ((h+1)/2) := by
  have h' : h ≤ 2*((h+1)/2) := by omega
  have H : (h:ℝ) ≤ 2*(((h+1)/2:ℤ):ℝ) := by exact_mod_cast h'
  unfold decode unit; norm_num; linarith

theorem probe_target_sound {i : Inputs} {m R : ℝ} {M t : ℤ} (hs : ScalarBounds i m R M) (ht : 0 ≤ t) :
    decode (i.residual+div (mul (4*(i.mass-1)) t) (3*unit)) ≤ 1-2*m+4*m*decode t/3 := by
  have H := div_sound (mul (4*(i.mass-1)) t) (3*unit) (by decide)
  rw [dthree] at H
  have hmul := mul_sound (4*(i.mass-1)) t
  rw [scaled] at hmul
  norm_num only [Int.cast_ofNat] at hmul
  have hh := mul_le_mul_of_nonneg_right hs.floor_lo ((decoded_nonneg_iff _).mpr ht)
  rw [dadd]
  linarith [hs.residual_le]

end DiffBases.Certificate
