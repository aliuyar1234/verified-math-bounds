import FugledeCyclic.LowerTiles

namespace FugledeCyclic
open Finset
variable {N M p n r : ℕ} [NeZero N] [NeZero M] {A D : Finset (ZMod N)}

theorem TilesWith.pure_nonzero (h : TilesWith N A D) (hp : p.Prime)
    {y : ZMod N} (ho : addOrderOf y ∣ p^n) (hz : ∑ x ∈ A, charPair N x y = 0) :
    ∑ d ∈ D, charPair N d y ≠ 0 := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp ho
  have hj0 : 0 < j := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,pow_zero] at hj
    have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hj)
    rw [one_smul] at hh
    exact vanish_ne_zero A h.1 hz hh
  have hd : p^j ∣ N := hj ▸ order_dvd_N y
  have hj' : j ∈ Icc 1 (padicValNat p N) := mem_Icc.mpr
    ⟨hj0,(Nat.pow_dvd_iff_le_padicValNat hp.ne_one (NeZero.ne _)).mp hd⟩
  have hA := (pureZero_iff pow_padicValNat_dvd hj' hj).mpr hz
  rw [h.partition hp pow_padicValNat_dvd rfl,mem_sdiff] at hA
  exact fun hz' => hA.2 ((pureZero_iff pow_padicValNat_dvd hj' hj).mpr hz')

omit [NeZero M] in
theorem order_red_dvd (hd : M ∣ N) (y : ZMod N) : addOrderOf (red M y) ∣ addOrderOf y := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,red_eq hd,← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]

theorem TilesWith.transfer_pure (he : N = r*M) (h : TilesWith N A D) {a : ZMod N}
    (ha : fiber A r a = A) (b : ZMod N) (hp : p.Prime)
    {y : ZMod N} (ho : addOrderOf y ∣ p^n) (hz : ∑ d ∈ D, charPair N d y ≠ 0) :
    ∑ d ∈ lower M r b D, charPair M d (red M y) ≠ 0 := by
  have hl := h.lower_fixed he ha b
  intro hw
  have hne := vanish_ne_zero _ hl.2.1 hw
  have hy : y ≠ 0 := by rintro rfl; exact hne (by simp [red])
  have hd : M ∣ N := by rw [he]; exact dvd_mul_left ..
  exact hl.pure_nonzero hp ((order_red_dvd hd y).trans ho)
    ((fixed_vanish he ha y).mpr ((h.vanish y hy).resolve_right hz)) hw

theorem TilesWith.vanish_of_order_coprime (h : TilesWith N A D) {y : ZMod N}
    (hy : y ≠ 0) {k : ℕ} (hc : (addOrderOf y).Coprime k)
    (hz : ∑ d ∈ D, charPair N d (k • y) ≠ 0) : ∑ a ∈ A, charPair N a y = 0 := by
  apply (h.vanish y hy).resolve_right
  intro hw
  apply hz
  rwa [charSum_zero_iff,addOrderOf_nsmul,hc.gcd_eq_one,Nat.div_one,← charSum_zero_iff]

theorem order_other_component {P Q : ℕ} (hN : N ∣ P*Q) (y : ZMod N) :
    addOrderOf (P • y) ∣ Q := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,mul_comm,
    ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact (order_dvd_N y).trans hN

omit [NeZero M] in
theorem red_smul (hd : M ∣ N) (k : ℕ) (y : ZMod N) :
    red M (k • y) = k • red M y := by rw [red_eq hd,map_nsmul,red_eq hd]

end FugledeCyclic
