import DiffBases.ProbeProgram

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem fixed_mono : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem dunit : decode unit=1 := by norm_num [decode,unit]

/-- Four pair contributions and the outer baseline are bounded jointly.
This keeps the subtraction of the baseline from the bulk term in the
same direction as the rounding in the probe. -/
theorem probe_numeric_bound (q : ProbeValues) (a h J : ℤ)
    {target seed near bulk overlap core cross charge : ℝ} (hN : 0 ≤ near)
    (hseed : decode a ≤ seed) (hnear : near ≤ decode q.near) (hbulk : bulk ≤ decode q.bulk)
    (hJ : overlap ≤ decode J) (hh : 0 ≤ decode h) (hcore : core ≤ decode q.core)
    (hcross : cross ≤ decode q.cross)
    (hpay : target ≤ core+cross+near*bulk+decode h*(1-seed-near+overlap)+charge) :
    target ≤ decode (q.rhs a h J)+charge := by
  let head := max 0 (q.bulk-h)
  have hc : bulk-decode h ≤ decode head := by
    change _ ≤ decode (max 0 (q.bulk-h))
    rw [fixed_mono.map_max,fixed_sub]
    exact (sub_le_sub_right hbulk _).trans (le_max_right _ _)
  have hh0 : 0 ≤ decode head := (decoded_nonneg_iff _).mpr (le_max_left _ _)
  have H := ((mul_le_mul_of_nonneg_left hc hN).trans (mul_le_mul_of_nonneg_right hnear hh0)).trans
    (mulUp_sound q.near head)
  have hO := mulUp_sound h (unit-a+J)
  rw [fixed_add,fixed_sub,dunit] at hO
  have H' := (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_left hseed 1) hJ) hh).trans hO
  unfold ProbeValues.rhs
  rw [fixed_add,fixed_add,fixed_add]
  change target ≤ _+decode (mulUp q.near head)+_+charge
  linarith

theorem product_upper (a b c : ℤ) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : A ≤ decode a) (hb : B ≤ decode b) (hc : C ≤ decode c) :
    A*B*C ≤ decode (mulUp (mulUp a b) c) := by
  have hab := (mul_le_mul ha hb hB (hA.trans ha)).trans (mulUp_sound a b)
  exact (mul_le_mul hab hc hC ((mul_nonneg hA hB).trans hab)).trans (mulUp_sound _ _)

theorem charge_comparison (q : ProbeValues) (a h J deficit : ℤ) {target : ℝ}
    (ht : decode q.target ≤ target) (hpay : target ≤ decode (q.rhs a h J)+decode q.coefficient*decode deficit) :
    q.target ≤ q.rhs a h J+mulUp q.coefficient deficit := by
  have H := ht.trans (hpay.trans (add_le_add (le_refl _) (mulUp_sound q.coefficient deficit)))
  rw [← fixed_add] at H
  unfold decode unit at H
  have H' := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100000000000000)).mp H
  exact_mod_cast H'

end DiffBases.Certificate
