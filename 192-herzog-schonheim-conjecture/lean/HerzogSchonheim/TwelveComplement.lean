module

public import HerzogSchonheim.ElevenNormalizer
import Mathlib.GroupTheory.Transfer

/-! # A transitive group on twelve letters has no normal subgroup of index eleven -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {M : Subgroup (Perm X)} [IsPretransitive M X]

omit [DecidableEq X] in
theorem no_eleven_quotient (hc : Nat.card X = 12)
    (B : Subgroup M) [B.Normal] (hi : B.index = 11) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Q : Sylow 3 B := Classical.arbitrary _
  let T := (Q : Subgroup B).map B.subtype
  let W := normalizer (T : Set M)
  have hw : W ⊔ B = ⊤ := Q.normalizer_sup_eq_top
  have hd : 11 ∣ Nat.card W := by
    have hh := normal_index_split W B
    rw [hw,index_top,mul_one] at hh
    have hv := (relIndex_dvd_card W B)
    rw [hh] at hv
    have hl := W.index_mul_card
    have hm := M.card_subgroup_dvd_card
    rw [Nat.card_perm,hc,← B.index_mul_card,hi] at hm
    exact ((by decide : Nat.Prime 11).dvd_mul.mp (show 11 ∣ W.index * Nat.card W by
      rw [hl,← B.index_mul_card,hi];exact dvd_mul_right _ _)).resolve_left (fun h =>
        (by decide : ¬11*11 ∣ Nat.factorial 12) ((mul_dvd_mul_left _ (h.trans hv)).trans hm))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 11 hd
  let L := (zpowers z).map W.subtype
  have hL : Nat.card L = 11 := by rw [show L = _ from rfl,card_map_of_injective W.subtype_injective,
    Nat.card_zpowers,hz]
  have hp : IsPGroup 11 L := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hc];decide)
  have ht : IsPGroup 3 T := Q.isPGroup'.map _
  obtain ⟨k,hk⟩ := ht.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  have hu : (orbit T x).ncard < 11 := by
    have h := Set.ncard_le_card (orbit T x)
    rcases k with _|_|_|k
    · simp [hk]
    · simp [hk]
    · simp [hk]
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ k+3)
    norm_num at this
    omega
  have hle : L ≤ W := map_subtype_le _
  have hx' (y : X) (hy : y ∈ orbit T x) : y ∈ fixedPoints L X := by
    by_contra hn
    have hh : orbit L y ⊆ orbit T x := by
      obtain ⟨t,rfl⟩ := hy
      rintro _ ⟨g,rfl⟩
      have he := (mem_normalizer_iff.mp (hle g.property) t.val).mp t.property
      refine ⟨⟨_,he⟩,?_⟩
      change (g.val * t.val * g.val⁻¹) • x = g.val • (t.val • x)
      rw [mul_smul,mul_smul,show g.val⁻¹ • x = x from hx g⁻¹]
    have := Set.ncard_le_ncard hh
    rw [moving_orbit (by decide : Nat.Prime 11) L hp y hn (by omega)] at this
    omega
  have hne : ∃ y : X, y ∉ fixedPoints L X := by
    by_contra! h
    have he : z = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      ext y
      exact h y (⟨z.val,mem_map.mpr ⟨z,mem_zpowers _,rfl⟩⟩ : L)
    rw [he,orderOf_one] at hz
    contradiction
  obtain ⟨y,hy⟩ := hne
  have hsub : orbit T x ⊆ (orbit L y)ᶜ := by
    rintro a ha ⟨g,rfl⟩
    have hy' := hx' _ ha g⁻¹
    rw [inv_smul_smul] at hy'
    rw [← hy'] at ha
    exact hy (hx' _ ha)
  have he := Set.ncard_le_ncard hsub
  rw [Set.ncard_compl,moving_orbit (by decide : Nat.Prime 11) L hp y hy (by omega),hc] at he
  have h3 : ¬3 ∣ T.index := by
    rw [show T = _ from rfl,index_map_subtype,hi]
    exact Nat.prime_three.not_dvd_mul Q.not_dvd_index (by decide)
  have hv := orbit_multiple T x
  rw [hc] at hv
  have := (Nat.prime_three.dvd_mul.mp (dvd_trans (by decide : 3 ∣ 12) hv)).resolve_right h3
  have := (Set.ncard_pos (Set.toFinite (orbit T x))).mpr ⟨x,mem_orbit_self _⟩
  omega

end HerzogSchonheim

