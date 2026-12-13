module

public import HerzogSchonheim.NineActive
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Normalizing seven moving letters within the alternating group -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {s : Finset X}

private theorem seven_support (hc : Nat.card X ≤ 10) (hs : s.card = 7)
    {f : Perm X} (hf : f.support ⊆ s) (ho : orderOf f = 7) : f.support = s := by
  have hh : IsCycle f := isCycle_of_prime_order (by rw [ho];decide) (by
    have hu := f.support.card_le_univ
    rw [← Nat.card_eq_fintype_card] at hu
    omega)
  exact Finset.eq_of_subset_of_card_le hf (by rw [hs,← hh.orderOf,ho])

private theorem small_involution (hs : s.card = 7) {t : Perm X} (ht : t.support ⊆ s)
    (ht2 : orderOf t = 2) (he : sign t = 1) : t.support.card ≤ 4 := by
  have hh := Finset.card_le_card ht
  have ho : t^2 = 1 := by rw [← ht2,pow_orderOf_eq_one]
  rw [sign_of_pow_two_eq_one ho,t.card_fixedPoints,Nat.sub_sub_self t.sum_cycleType_le,
    sum_cycleType] at he
  have hd : 2 ∣ t.support.card := by
    rw [← sum_cycleType,cycleType_of_pow_prime_eq_one ho,Multiset.sum_replicate,nsmul_eq_mul]
    exact dvd_mul_left _ _
  by_contra! h
  rw [show t.support.card = 6 by omega] at he
  exact (by decide : (-1:ℤˣ)^(6/2:ℕ) ≠ 1) he

theorem seven_normalizer {U : Finset X} (hc : Nat.card X ≤ 10) (hU : U.card ≤ 8)
    (M : Subgroup (Perm X)) (hM : ∀ t ∈ M, t.support ⊆ U ∧ sign t = 1)
    (h7 : 7 ∣ Nat.card M) (P : Sylow 7 M) : ¬2 ∣ Nat.card (normalizer (P : Set M)) := by
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  have hn : 7 ∣ Nat.card P :=
    (hp.dvd_mul.mp (show 7 ∣ (P : Subgroup M).index * Nat.card P by
      rwa [index_mul_card])).resolve_left P.not_dvd_index
  have hv : Nat.card P = 7 := by
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    have hd := (P : Subgroup M).card_subgroup_dvd_card.trans M.card_subgroup_dvd_card
    rw [Nat.card_perm] at hd
    have hh := hd.trans (Nat.factorial_dvd_factorial hc)
    rcases k with _ | _ | k
    · rw [hk,pow_zero] at hn
      contradiction
    · exact hk
    exact False.elim ((by decide : ¬7^2 ∣ Nat.factorial 10)
      ((pow_dvd_pow _ (show 2 ≤ k+2 by omega)).trans (hk ▸ hh)))
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' 7 hn
  let s := w.val.val.support
  have hw' : orderOf w.val.val = 7 := by rw [orderOf_coe,orderOf_coe,hw]
  have hs : s.card = 7 := by
    have hu := w.val.val.support.card_le_univ
    rw [← Nat.card_eq_fintype_card] at hu
    exact (isCycle_of_prime_order (σ := w.val.val) (by rw [hw'];decide) (by omega)).orderOf.symm.trans hw'
  have hsU : s ⊆ U := (hM _ w.val.property).1
  have hw0 : w ≠ 1 := by intro h;rw [h,orderOf_one] at hw;omega
  have hwS (a : (P : Subgroup M)) : a.val.val.support ⊆ s := by
    have hh : a ∈ zpowers w := by rw [zpowers_eq_top_of_prime_card hv hw0];trivial
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    simpa [s] using support_zpow_le w.val.val j
  have ht (a : (P : Subgroup M)) (ha : a ≠ 1) : a.val.val.support = s := by
    have ha' : orderOf a = 7 := by
      have hh := orderOf_dvd_natCard a
      rw [hv] at hh
      exact (hp.eq_one_or_self_of_dvd _ hh).resolve_left (by simpa using ha)
    exact seven_support hc hs (hwS a) (by rwa [orderOf_coe,orderOf_coe])
  intro hd
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' 2 hd
  let t : Perm X := u.val.val
  have hu' : orderOf t = 2 := by rw [show t = _ from rfl,orderOf_coe,orderOf_coe,hu]
  obtain ⟨htu,hte⟩ := hM _ u.val.property
  have htm : ∀ x ∈ s, t x ∈ s := by
    have hy := (mem_normalizer_iff.mp u.property w.val).mp w.property
    have hy' : (t * w.val.val * t⁻¹).support ⊆ s := hwS ⟨_,hy⟩
    rw [support_conj] at hy'
    exact fun x hx => hy' (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
  have hts : t.support ⊆ s := by
    intro x hx
    by_contra hn
    have htx := mem_support.mp hx
    have hx' : t x ∈ t.support := mem_support.mpr (fun h => htx (t.injective h))
    have ht2 : t (t x) = x := congrArg (fun σ : Perm X => σ x)
      (show t*t = 1 by rw [← sq,← hu',pow_orderOf_eq_one])
    have hn' : t x ∉ s := fun h => hn (ht2 ▸ htm _ h)
    have hc' : (U \ s).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hsU];omega
    exact htx (Finset.card_le_one.mp hc' _ (mem_sdiff.mpr ⟨htu hx',hn'⟩) _ (mem_sdiff.mpr ⟨htu hx,hn⟩))
  have hl := small_involution hs hts hu' hte
  have he : 1 < (s \ t.support).card := by rw [Finset.card_sdiff_of_subset hts];omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp he
  obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hys,hyt⟩ := Finset.mem_sdiff.mp hy
  have htx : t x = x := not_not.mp (mt mem_support.mpr hxt)
  have hty : t y = y := not_not.mp (mt mem_support.mpr hyt)
  have hfree (a : (P : Subgroup M)) (h : a.val.val x = x) : a = 1 := by
    by_contra h'
    exact mem_support.mp ((ht _ h').symm ▸ hxs : x ∈ a.val.val.support) h
  have hi : Function.Injective (fun a : (P : Subgroup M) => a.val.val x) := by
    intro a b hab
    apply inv_mul_eq_one.mp
    apply hfree
    change a.val.val⁻¹ (b.val.val x) = x
    rw [show b.val.val x = a.val.val x from hab.symm];simp
  let f (a : (P : Subgroup M)) := a.val.val x
  have hh : univ.image f = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hi,
      Finset.card_univ,← Nat.card_eq_fintype_card,hv,hs])
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    by_cases h : a = 1
    · subst a;exact hxs
    rw [← ht _ h]
    exact mem_support.mpr (fun he => h (hfree _ (a.val.val.injective he)))
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (show y ∈ univ.image f by rw [hh];exact hys)
  have hne : a ≠ 1 := by intro h;subst a;exact hxy ha
  have hconj := (mem_normalizer_iff.mp u.property a.val).mp a.property
  have hco : t * a.val.val * t⁻¹ = a.val.val := by
    suffices he : (⟨_,hconj⟩ : (P : Subgroup M)) = a by exact congrArg (fun v : (P : Subgroup M) => v.val.val) he
    apply hi
    change (t * a.val.val * t⁻¹) x = a.val.val x
    rw [Perm.mul_apply,Perm.mul_apply,show t⁻¹ x = x by simpa using congrArg (⇑t⁻¹) htx.symm,
      show a.val.val x = y from ha,hty]
  have hcomm : Commute t a.val.val := mul_inv_eq_iff_eq_mul.mp hco
  have hcycle : IsCycle a.val.val := isCycle_of_prime_order (by
    rw [orderOf_coe,orderOf_coe]
    have h := orderOf_dvd_natCard a
    rw [hv] at h
    rw [(hp.eq_one_or_self_of_dvd _ h).resolve_left (by simpa using hne)];decide) (by
      have h := orderOf_dvd_natCard a
      rw [hv] at h
      rw [ht a hne,hs,orderOf_coe,orderOf_coe,
        (hp.eq_one_or_self_of_dvd _ h).resolve_left (by simpa using hne)]
      decide)
  have he : t = 1 := by
    ext z
    by_cases hz : z ∈ s
    · obtain ⟨k,rfl⟩ := hcycle.exists_pow_eq (mem_support.mp (by rwa [ht _ hne] : x ∈ a.val.val.support))
        (mem_support.mp (by rwa [ht _ hne] : z ∈ a.val.val.support))
      exact (congrArg (fun σ : Perm X => σ x) (hcomm.pow_right k).eq).trans
        (by simp [htx])
    exact not_not.mp (fun h => hz (hts (mem_support.mpr h)))
  rw [he,orderOf_one] at hu'
  contradiction

end HerzogSchonheim
