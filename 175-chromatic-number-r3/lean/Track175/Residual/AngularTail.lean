module

public import Track175.Residual.Precision

@[expose] public section

namespace Track175.Words
open Legendre
set_option maxHeartbeats 1500000

theorem energy_sub {x : ℝ} (hx : |x| < 1) (u v p q : ℝ) :
    100 * energy x (u-p) (v-q) ≤ 101 * energy x u v + 10100 * energy x p q := by
  have ha : 100*(u-p)^2 ≤ 101*u^2 + 10100*p^2 := by nlinarith [sq_nonneg (u+100*p)]
  have hb : 100*((v-q)-x*(u-p))^2 ≤ 101*(v-x*u)^2 + 10100*(q-x*p)^2 := by
    linarith [sq_nonneg ((v-x*u)+100*(q-x*p))]
  have hc := div_le_div_of_nonneg_right hb (denominator hx).le
  unfold energy
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hc
  linarith

theorem energy_checked {a b : ℤ} {y t : ℕ} (ha : |a| < b) (hb : 0 < b)
    (ht : energyCheck a b y t) :
    100 * energy ((a:ℝ)/b) (center y 16383) (center y 16384) ≤ 99 * ((t:ℝ)*2^64)^2 := by
  obtain ⟨_, hh⟩ := of_decide_eq_true ht
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hd := denominator (interior_angle hb ha)
  let u := (center y 16383:ℝ)
  let v := (center y 16384:ℝ)
  have he : 100*((u*u+v*v)*b-2*a*u*v)*b ≤
      99 * ((t:ℝ)*2^64)^2 * ((b:ℝ)*b-(a:ℝ)*a) := by
    unfold u v; exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (mul_pos hd (pow_pos hp 2))
  change 100 * energy ((a:ℝ)/b) u v * _ ≤ _
  rw [show 100 * energy ((a:ℝ)/b) u v * ((1-((a:ℝ)/b)^2)*(b:ℝ)^2) =
      100*((u*u+v*v)*b-2*a*u*v)*b by
        unfold energy
        rw [← mul_assoc, mul_assoc (100:ℝ), add_mul, div_mul_cancel₀ _ hd.ne']
        field_simp
        ring,
    show (1-((a:ℝ)/b)^2)*(b:ℝ)^2 = (b:ℝ)*b-(a:ℝ)*a by field_simp]
  exact he

theorem high_angle {a b : ℤ} {y t l : ℕ} (ha : |a| < b) (hb : 0 < b) (hu : b ≤ 4500000)
    (h : test a b y) (ht : energyCheck a b y t) (hl : 16383 ≤ l) :
    |(S:ℝ) * P ((a:ℝ)/b) l| ≤ t * 2^64 := by
  have ht' : 0 < t := (of_decide_eq_true ht).1
  have hr : (1:ℝ) ≤ t := by exact_mod_cast ht'
  let x := (a:ℝ)/b
  have hx : |x| < 1 := interior_angle hb ha
  have he := energy_checked ha hb ht
  have hh := sequence_energy h ha hb hu (show 16383+1 < N by decide)
  have hv := energy_sub hx (center y 16383) (center y 16384)
    (err a b y 16383) (err a b y 16384)
  simp only [err, sub_sub_cancel] at hv
  have htail := mul_le_mul_of_nonneg_left (Legendre.tail hx hl) (sq_nonneg (S:ℝ))
  have hs : (S:ℝ)^2 * energy x (P x 16383) (P x 16384) =
      energy x (S*P x 16383) (S*P x 16384) := by unfold energy; ring
  rw [hs] at htail
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
  apply htail.trans
  have ht1 : (1:ℝ)^2 ≤ (t:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr 2
  change energy x (err a b y 16383) (err a b y 16384) ≤ _ at hh
  change 100 * energy x (center y 16383) (center y 16384) ≤ _ at he
  change 100 * energy x (S*P x 16383) (S*P x 16384) ≤ _ at hv
  unfold err at hh
  norm_num at hh
  linarith only [hv, hh, he, ht1]

end Track175.Words
