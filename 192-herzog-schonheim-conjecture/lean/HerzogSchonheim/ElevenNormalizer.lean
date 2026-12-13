module

public import HerzogSchonheim.SevenStabilizer
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Normalizing eleven moving letters within the alternating group -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Finset
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {s : Finset X}

private theorem eleven_support (hc : Nat.card X = 12) (hs : s.card = 11)
    {f : Perm X} (hf : f.support ⊆ s) (ho : orderOf f = 11) : f.support = s := by
  have hh : IsCycle f := isCycle_of_prime_order (by rw [ho];decide) (by
    have hu := f.support.card_le_univ
    rw [← Nat.card_eq_fintype_card] at hu
    omega)
  exact Finset.eq_of_subset_of_card_le hf (by rw [hs,← hh.orderOf,ho])

theorem eleven_normalizer (hc : Nat.card X = 12)
    {M : Subgroup (Perm X)} (P : Sylow 11 M) (hv : Nat.card P = 11)
    (u : normalizer (P : Set M)) (hu : u ≠ 1) :
    10 ≤ u.val.val.support.card ∧ u.val.val.support.card ≤ 11 := by
  have hp : Nat.Prime 11 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  have hn : 11 ∣ Nat.card P := dvd_of_eq hv.symm
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' 11 hn
  let s := w.val.val.support
  have hw' : orderOf w.val.val = 11 := by rw [orderOf_coe,orderOf_coe,hw]
  have hs : s.card = 11 := by
    have hu := w.val.val.support.card_le_univ
    rw [← Nat.card_eq_fintype_card] at hu
    exact (isCycle_of_prime_order (σ := w.val.val) (by rw [hw'];decide) (by omega)).orderOf.symm.trans hw'
  have hw0 : w ≠ 1 := by intro h;rw [h,orderOf_one] at hw;omega
  have hwS (a : (P : Subgroup M)) : a.val.val.support ⊆ s := by
    have hh : a ∈ zpowers w := by rw [zpowers_eq_top_of_prime_card hv hw0];trivial
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    simpa [s] using support_zpow_le w.val.val j
  have ht (a : (P : Subgroup M)) (ha : a ≠ 1) : a.val.val.support = s := by
    have ha' : orderOf a = 11 := by
      have hh := orderOf_dvd_natCard a
      rw [hv] at hh
      exact (hp.eq_one_or_self_of_dvd _ hh).resolve_left (by simpa using ha)
    exact eleven_support hc hs (hwS a) (by rwa [orderOf_coe,orderOf_coe])
  let t : Perm X := u.val.val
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
    have hts : s.map t.toEmbedding = s := Finset.eq_of_subset_of_card_le
      (by intro a ha;obtain ⟨b,hb,rfl⟩ := mem_map.mp ha;exact htm b hb) (by simp)
    have hn' : t x ∉ s := by
      intro hx
      rw [← hts] at hx
      obtain ⟨v,hv,he⟩ := mem_map.mp hx
      exact hn (t.injective he ▸ hv)
    have hc' : (univ \ s).card ≤ 1 := by rw [Finset.card_sdiff_of_subset (subset_univ _),
      card_univ,← Nat.card_eq_fintype_card];omega
    exact htx (Finset.card_le_one.mp hc' _ (mem_sdiff.mpr ⟨mem_univ _,hn'⟩) _ (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
  refine ⟨?_,(Finset.card_le_card hts).trans_eq hs⟩
  by_contra! hl
  change t.support.card < 10 at hl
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
  exact hu (Subtype.ext (Subtype.ext he))

end HerzogSchonheim
