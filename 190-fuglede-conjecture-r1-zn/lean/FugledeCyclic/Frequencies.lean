import FugledeCyclic.Orders

namespace FugledeCyclic
open Finset
variable {N p n r s t : ℕ} [NeZero N] {D : Finset (ZMod N)}

omit [NeZero N] in
theorem scaled_order {M : ℕ} [NeZero M] (he : N = r*M) (hr : r ≠ 0) (a b : ℕ) :
    addOrderOf (r • ((a : ZMod N) - (b : ZMod N))) =
      addOrderOf ((a : ZMod M) - (b : ZMod M)) := by
  have hh (k : ℕ) : addOrderOf (r • ((a : ZMod N) - b)) ∣ k ↔
      addOrderOf ((a : ZMod M) - b) ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
      smul_comm k r, nsmul_sub, nsmul_sub, nsmul_sub, sub_eq_zero, sub_eq_zero]
    simp only [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    rw [he,Nat.ModEq.mul_left_cancel_iff' hr]
  exact Nat.dvd_antisymm ((hh _).mpr dvd_rfl) ((hh _).mp dvd_rfl)

theorem nonzero_at_digit_diff (hp : p.Prime) (he : N = r*p^n) (hd : D.Nonempty)
    {a b : ℕ} (ha : a ∈ digitSet p n (pureZeroLevels N p n D))
    (hb : b ∈ digitSet p n (pureZeroLevels N p n D)) :
    ∑ d ∈ D, charPair N d (r • ((a : ZMod N) - b)) ≠ 0 := by
  have hn : p^n ∣ N := by rw [he]; exact dvd_mul_left _ _
  have hr : r ≠ 0 := left_ne_zero_of_mul (he ▸ NeZero.ne N : r * p^n ≠ 0)
  have : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨ha',ha''⟩ := mem_digitSet.mp ha
  obtain ⟨hb',hb''⟩ := mem_digitSet.mp hb
  by_cases hab : a = b
  · subst b
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr hd).ne'
  have ea : (a : ZMod (p^n)).val = a := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt ha']
  have eb : (b : ZMod (p^n)).val = b := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb']
  have hne : (a : ZMod (p^n)) ≠ b :=
    fun h => hab (ea.symm.trans ((congrArg ZMod.val h).trans eb))
  obtain ⟨j,hj,ho⟩ := diff_order hp (mul_one (p^n)).symm hne (by simp [Nat.ModEq,Nat.mod_one])
  intro hz
  have hmem := (pureZero_iff hn hj ((scaled_order he hr a b).trans ho)).mpr hz
  have hf := diff_digit hp (mul_one (p^n)).symm (Nat.coprime_one_right _) hj ho
  rw [ea,eb] at hf
  exact hf ((ha'' j hmem).trans (hb'' j hmem).symm)

/-- Each frequency is t(d + p^n b). Multiplication by s retains the digit
difference, and gives zero on the second summand. -/
def freq (N p n t : ℕ) (a b : ℕ) : ZMod N :=
  (↑(t * (a + p^n*b)) : ZMod N)

omit [NeZero N] in
theorem freq_scale (he : N = p^n*(s*t)) (a b : ℕ) :
    s • freq N p n t a b = (s*t) • (a : ZMod N) := by
  have hz : (p : ZMod N)^n * (s*t : ZMod N) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_pow] using
      (show (↑(p^n*(s*t)) : ZMod N) = 0 by rw [← he,ZMod.natCast_self])
  simp only [freq, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, nsmul_eq_mul]
  linear_combination (b : ZMod N) * hz

theorem freq_injective (he : N = p^n*(s*t)) (J : Finset ℕ) :
    Function.Injective (fun z : digitSet p n J × Fin s => freq N p n t z.1 z.2) := by
  have he' : N = t * (p^n*s) := by rw [he]; ac_rfl
  have ht := left_ne_zero_of_mul (he' ▸ NeZero.ne N : t*(p^n*s) ≠ 0)
  have hp := left_ne_zero_of_mul (he ▸ NeZero.ne N : p^n*(s*t) ≠ 0)
  intro x y heq
  change freq N p n t x.1 x.2 = freq N p n t y.1 y.2 at heq
  rw [freq, freq, ZMod.natCast_eq_natCast_iff, he', Nat.ModEq.mul_left_cancel_iff' ht] at heq
  have hlt (z : digitSet p n J × Fin s) : z.1.val + p^n*z.2.val < p^n*s := by
    have hz := (mem_digitSet.mp z.1.property).1
    have hl := Nat.mul_le_mul_left (p^n) z.2.isLt
    rw [Nat.mul_succ] at hl
    omega
  have h := (Nat.mod_eq_of_lt (hlt x)).symm.trans (Eq.trans heq (Nat.mod_eq_of_lt (hlt y)))
  have ha := congrArg (· % p^n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_digitSet.mp x.1.property).1,
    Nat.mod_eq_of_lt (mem_digitSet.mp y.1.property).1] at ha
  rw [ha] at h
  exact Prod.ext (Subtype.ext ha) (Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
    (Nat.add_left_cancel h)))

end FugledeCyclic
