module

public import HerzogSchonheim.SevenOverlap
import Mathlib.GroupTheory.Transfer

/-! # A transitive kernel on fewer than forty-nine letters -/

public section
namespace HerzogSchonheim
open Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {U A : Subgroup G}

theorem no_seven_sylow (hG : ∀ V : Subgroup G, V ≠ ⊤ → 7 ≤ V.index)
    (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    (h7 : U.index = 7) (Q : Sylow 7 (G ⧸ U.normalCore))
    (hQ : (Q : Subgroup (G ⧸ U.normalCore)).Normal) : False := by
  let L := G ⧸ U.normalCore
  let f := QuotientGroup.mk' U.normalCore
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  let T := (Q : Subgroup L)
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  have hm (W : Subgroup L) (hw : W ≠ ⊤) : 7 ≤ W.index := by
    rw [← W.index_comap_of_surjective hf]
    exact hG _ (fun h => hw (index_eq_one.mp ((W.index_comap_of_surjective hf).symm.trans
      (index_eq_one.mpr h))))
  have he : Nat.card T = 7 := by
    have hh : 7 ∣ Nat.card L := h7 ▸ index_dvd_of_le U.normalCore_le
    rw [← T.index_mul_card] at hh
    have ht := (hp.dvd_mul.mp hh).resolve_left Q.not_dvd_index
    obtain ⟨k,hk⟩ := Q.isPGroup'.exists_card_eq
    change Nat.card T = 7^k at hk
    rcases k with _ | _ | k
    · rw [hk,pow_zero] at ht
      contradiction
    · exact hk
    have hu := T.card_subgroup_dvd_card.trans U.index_normalCore_dvd_factorial_index
    rw [h7] at hu
    exact False.elim ((by decide : ¬7^2 ∣ Nat.factorial 7)
      ((pow_dvd_pow _ (show 2 ≤ k+2 by omega)).trans (hk ▸ hu)))
  have hC : normalizer (T : Set L) ≤ centralizer (T : Set L) := by
    have ht : IsCyclic T := isCyclic_of_prime_card (p := 7) he
    have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective T.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,ht.card_mulAut,he,Nat.totient_prime hp,
      normalizer_eq_top_iff.mpr hQ,relIndex_top_right] at key
    have htop : centralizer (T : Set L) = ⊤ := by
      by_contra hn
      have := hm _ hn
      have := Nat.le_of_dvd (by decide) key
      omega
    rw [htop]
    exact le_top
  let K := (MonoidHom.transferSylow Q hC).ker
  have hk : K.index = 7 := (MonoidHom.ker_transferSylow_isComplement' Q hC).symm.index_eq_card.trans he
  exact hN _ ((K.index_comap_of_surjective hf).trans hk) (normal_comap f)

theorem no_seven_factor (hG : ∀ V : Subgroup G, V ≠ ⊤ → 7 ≤ V.index)
    (hN : ∀ V : Subgroup G, V.index = 7 → ¬V.Normal)
    (hd : 7 ∣ A.index) (hu : A.index < 49)
    (h7 : U.index = 7) (hk : A.normalCore ≤ U) (ht : A ⊔ U.normalCore = ⊤) : False := by
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  let X := G ⧸ A
  let N := U.normalCore
  let P : Sylow 7 N := Classical.arbitrary _
  let T := (P : Subgroup N).map N.subtype
  have hP : IsPGroup 7 T := P.isPGroup'.map _
  have hx (x : X) : (orbit T x).ncard = 7 := by
    have : IsPretransitive N X := by
      have hh (y : X) : ∃ n : N, n • (QuotientGroup.mk (1:G) : X) = y := by
        obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨n,hn,a,ha,rfl⟩ := mem_sup_of_normal_left.mp (show g ∈ N ⊔ A by
          rw [sup_comm,ht];trivial)
        refine ⟨⟨n,hn⟩,?_⟩
        change (QuotientGroup.mk (n*1) : G ⧸ A) = QuotientGroup.mk (n*a)
        rw [mul_one]
        exact QuotientGroup.eq.mpr (by simpa using ha)
      constructor
      intro a b
      obtain ⟨u,rfl⟩ := hh a
      obtain ⟨v,rfl⟩ := hh b
      exact ⟨v*u⁻¹,by rw [mul_smul,inv_smul_smul]⟩
    have hl : (stabilizer N x).index = A.index := index_stabilizer_of_transitive N x
    have h7' := hd.trans (hl ▸ index_dvd_of_le
      (show stabilizer N x ⊓ (P : Subgroup N) ≤ stabilizer N x from inf_le_left))
    rw [index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer] at h7'
    have hm := (hp.dvd_mul.mp h7').resolve_right P.not_dvd_index
    have hor : orbit P x = orbit T x := by
      ext z
      constructor
      · rintro ⟨s,rfl⟩
        exact ⟨⟨_,⟨s.val,s.property,rfl⟩⟩,rfl⟩
      rintro ⟨⟨_,s,hs,rfl⟩,rfl⟩
      exact ⟨⟨s,hs⟩,rfl⟩
    rw [hor] at hm
    obtain ⟨k,hk⟩ := hP.card_orbit x
    rw [Nat.card_coe_set_eq] at hk
    have hh : (orbit T x).ncard < 49 := (Set.ncard_le_card _).trans_lt hu
    rcases k with _ | _ | k
    · rw [hk,pow_zero] at hm;contradiction
    · exact hk
    have := Nat.pow_le_pow_right (by decide : 0 < 7) (show 2 ≤ k+2 by omega)
    exact False.elim (hh.not_ge (this.trans hk.ge))
  obtain ⟨Q,hQ⟩ := hP.exists_le_sylow
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  let V := Q.mapSurjective hf
  let W := (V : Subgroup (G ⧸ N))
  have hk' : A.normalCore ≤ f.ker := by
    rw [show f.ker = N from QuotientGroup.ker_mk' _]
    exact normal_le_normalCore.mpr hk
  refine no_seven_sylow hG hN h7 V ⟨?_⟩
  intro b hb u
  obtain ⟨g,rfl⟩ := hf u
  obtain ⟨d,hD,n,hn,rfl⟩ := mem_sup_of_normal_right.mp
    (show g ∈ normalizer (T : Set G) ⊔ N by rw [P.normalizer_sup_eq_top];trivial)
  have hn' : f n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
  change b ∈ W at hb
  obtain ⟨z,hz,rfl⟩ := (show b ∈ (Q : Subgroup G).map f from hb)
  let R := (↑(d • Q) : Subgroup G)
  have hr : T ≤ R := by
    intro x h
    exact ⟨d⁻¹*x*d,hQ (by simpa using
      (mem_normalizer_iff.mp ((normalizer (T : Set G)).inv_mem hD) x).mp h),by simp [mul_assoc]⟩
  have hr' : R.map f ≤ centralizer (W : Set (G ⧸ N)) := by
    rintro _ ⟨s,hs,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨t,ht',rfl⟩
    rw [← map_mul,← map_mul,← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker]
    apply hk'
    rw [normalCore_eq_ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    apply Equiv.ext
    intro x
    change (t*s) • x = (s*t) • x
    rw [mul_smul,mul_smul]
    exact seven_overlap Q.isPGroup' (d • Q).isPGroup' hQ hr hu (hx x) ht' hs
  have hh : W ⊔ R.map f = W := V.is_maximal' (V.isPGroup'.to_sup_of_normal_left'
    ((d • Q).isPGroup'.map f) (hr'.trans (centralizer_le_normalizer _))) le_sup_left
  have hv : R.map f ≤ W := hh ▸ (le_sup_right : R.map f ≤ W ⊔ R.map f)
  rw [map_mul,hn',mul_one,← map_inv,← map_mul,← map_mul]
  exact hv ⟨_,⟨z,hz,rfl⟩,rfl⟩

end HerzogSchonheim
