import FugledeCyclic.Digits
import FugledeCyclic.Cyclotomic

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] {x y : ZMod N}

theorem order_dvd_iff_modEq {r s : ℕ} (hr : 0 < r) (he : N = r * s) :
    addOrderOf (x-y) ∣ r ↔ x.val ≡ y.val [MOD s] := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_sub, sub_eq_zero,
    ← Nat.ModEq.mul_left_cancel_iff' hr.ne', ← he, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    nsmul_eq_mul, nsmul_eq_mul]

theorem diff_order (hp : p.Prime) (he : N = p^n * m)
    (hxy : x ≠ y) (hm : x.val ≡ y.val [MOD m]) :
    ∃ j ∈ Icc 1 n, addOrderOf (x-y) = p^j := by
  have hd := (order_dvd_iff_modEq (pow_pos hp.pos n) he).mpr hm
  obtain ⟨j,hj,h⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨j,mem_Icc.mpr ⟨?_,hj⟩,h⟩
  by_contra! hz
  rw [show j = 0 by omega, pow_zero] at h
  have hz' := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h)
  rw [one_smul, sub_eq_zero] at hz'
  exact hxy hz'

theorem diff_digit (hp : p.Prime) (he : N = p^n * m) (hm : Nat.Coprime p m)
    (hj : j ∈ Icc 1 n) (ho : addOrderOf (x-y) = p^j) :
    dig p n j x.val ≠ dig p n j y.val := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hi (k : ℕ) (hk : k ≤ n) : addOrderOf (x-y) ∣ p^k ↔
      x.val ≡ y.val [MOD p^(n-k)] ∧ x.val ≡ y.val [MOD m] := by
    rw [Nat.modEq_and_modEq_iff_modEq_mul (hm.pow_left _)]
    apply order_dvd_iff_modEq (pow_pos hp.pos _)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, he]
  have h := (hi j hu).mp (dvd_of_eq ho)
  intro hd
  have hs := modEq_step h.1 hd
  rw [show n-j+1 = n-(j-1) by omega] at hs
  have hf := (hi (j-1) (by omega)).mpr ⟨hs,h.2⟩
  rw [ho, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hf
  omega

theorem IsSpectralPair.sameFiber {A B : Finset (ZMod N)}
    (h : IsSpectralPair N A B) (hp : p.Prime) (he : N = p^n * m)
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hm : x.val ≡ y.val [MOD m]) :
    ∃ j ∈ pureZeroLevels N p n B, addOrderOf (x-y) = p^j := by
  obtain ⟨j,hj,ho⟩ := diff_order hp he hxy hm
  have hn : p^n ∣ N := ⟨m,he⟩
  exact ⟨j, (pureZero_iff hn hj ho).mpr (h.symm.2.2 _ hx _ hy hxy), ho⟩

theorem IsSpectralPair.fiberBound {A B : Finset (ZMod N)}
    (h : IsSpectralPair N A B) (hp : p.Prime) (he : N = p^n * m)
    (hm : Nat.Coprime p m) :
    A.card ≤ p ^ (pureZeroLevels N p n B).card * m := by
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (he ▸ NeZero.pos N : 0 < p^n * m)
  let J := pureZeroLevels N p n B
  let f : A → (J → Fin p) × Fin m := fun a =>
    (digitCode hp.pos n J a.val.val, ⟨a.val.val % m, Nat.mod_lt _ hmpos⟩)
  have hi : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hm' : x.val.val ≡ y.val.val [MOD m] := congrArg Fin.val (congrArg Prod.snd heq)
    obtain ⟨j,hj,ho⟩ := h.sameFiber hp he x.property y.property hne hm'
    exact diff_digit hp he hm (pureZeroLevels_subset p n B hj) ho
      (congrArg Fin.val (congrFun (congrArg Prod.fst heq) ⟨j,hj⟩))
  simpa [J] using Fintype.card_le_of_injective f hi

end FugledeCyclic
