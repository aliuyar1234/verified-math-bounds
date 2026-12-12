import FugledeCyclic.Pairing

noncomputable section
namespace FugledeCyclic
open Polynomial Finset
variable {N p n d j : ℕ} [NeZero N] {A : Finset (ZMod N)}

def mask (A : Finset (ZMod N)) : ℤ[X] := ∑ x ∈ A, X ^ x.val

theorem mask_apply (A : Finset (ZMod N)) (y : ZMod N) :
    aeval (ZMod.stdAddChar y) (mask A) = ∑ x ∈ A, charPair N x y := by
  simp only [mask, map_sum, map_pow, aeval_X, charPair_std,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem std_primitive (y : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar y) (addOrderOf y) := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
  · intro l hl
    rw [← AddChar.map_nsmul_eq_pow, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff] at hl
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hl

theorem charSum_zero_iff (A : Finset (ZMod N)) (y : ZMod N) :
    (∑ x ∈ A, charPair N x y) = 0 ↔ cyclotomic (addOrderOf y) ℤ ∣ mask A := by
  have ht := std_primitive y
  have ho : 0 < addOrderOf y := addOrderOf_pos y
  rw [← mask_apply, cyclotomic_eq_minpoly ht ho]
  refine ⟨minpoly.isIntegrallyClosed_dvd (ht.isIntegral ho), ?_⟩
  rintro ⟨f, hf⟩
  rw [hf, map_mul, minpoly.aeval, zero_mul]

theorem order_div (hd : d ∣ N) : addOrderOf (↑(N / d) : ZMod N) = d := by
  rw [ZMod.addOrderOf_coe _ (NeZero.ne N), Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd (NeZero.ne N)]

theorem mem_pureZeroLevels (hn : p ^ n ∣ N) (hj : j ∈ Icc 1 n) :
    j ∈ pureZeroLevels N p n A ↔ cyclotomic (p ^ j) ℤ ∣ mask A := by
  have hd : p ^ j ∣ N := dvd_trans (pow_dvd_pow _ (mem_Icc.mp hj).2) hn
  simp only [pureZeroLevels, mem_filter, hj, true_and, charSum_zero_iff, order_div hd]

theorem pureZero_iff (hn : p ^ n ∣ N) (hj : j ∈ Icc 1 n)
    {y : ZMod N} (hy : addOrderOf y = p ^ j) :
    j ∈ pureZeroLevels N p n A ↔ (∑ x ∈ A, charPair N x y) = 0 := by
  rw [mem_pureZeroLevels hn hj, charSum_zero_iff, hy]

omit [NeZero N] in
theorem pureZeroLevels_subset (p n : ℕ) (A : Finset (ZMod N)) :
    pureZeroLevels N p n A ⊆ Icc 1 n := filter_subset _ _

theorem pureZeroLevels_dvd (hp : p.Prime) (hn : p ^ n ∣ N) (A : Finset (ZMod N)) :
    p ^ (pureZeroLevels N p n A).card ∣ A.card := by
  let J := pureZeroLevels N p n A
  have hi (i : ℕ) := cyclotomic.irreducible (pow_pos hp.pos i)
  have hdiv : (∏ i ∈ J, cyclotomic (p^i) ℤ) ∣ mask A := by
    refine Finset.prod_dvd_of_isRelPrime ?_ fun i h => (mem_pureZeroLevels hn
      (pureZeroLevels_subset p n A h)).mp h
    intro i _ j _ hne
    refine (hi i).isRelPrime_iff_not_dvd.mpr fun hd => hne ?_
    apply (pow_right_strictMono₀ hp.one_lt).injective
    exact cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic _ _)
      (cyclotomic.monic _ _) (Irreducible.associated_of_dvd (hi i) (hi j) hd))
  have : Fact p.Prime := ⟨hp⟩
  have he : (evalRingHom (1 : ℤ)) (∏ i ∈ J, cyclotomic (p^i) ℤ) = (p : ℤ) ^ J.card := by
    rw [map_prod, ← prod_const]
    refine prod_congr rfl fun i h => ?_
    cases i with
    | zero => exact False.elim (by simpa using (mem_Icc.mp (pureZeroLevels_subset p n A h)).1)
    | succ i => exact eval_one_cyclotomic_prime_pow i
  have h := map_dvd (evalRingHom (1 : ℤ)) hdiv
  rw [he] at h
  have hm : evalRingHom (1 : ℤ) (mask A) = (A.card : ℤ) := by simp [mask]
  rw [hm] at h
  exact_mod_cast h

theorem pureZeroLevels_card_le (hp : p.Prime) (hn : p ^ n ∣ N) (hA : A.Nonempty) :
    (pureZeroLevels N p n A).card ≤ padicValNat p A.card :=
  (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (card_pos.mpr hA).ne').mp (pureZeroLevels_dvd hp hn A)

end FugledeCyclic
