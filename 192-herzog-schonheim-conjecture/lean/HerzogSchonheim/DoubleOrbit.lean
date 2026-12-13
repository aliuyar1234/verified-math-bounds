module

public import HerzogSchonheim.NearDegree
import Mathlib.Tactic.IntervalCases

/-! # Two orbits in a transitive action of degree twice a prime -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

theorem over_normalizer [Fact p.Prime] (P : Sylow p G) {C : Subgroup G}
    (h : normalizer (P : Set G) ≤ C) : C.index ≡ 1 [MOD p] := by
  have hp : (P : Subgroup G) ≤ C := le_normalizer.trans h
  have ha := card_sylow_modEq_one p G
  have hb := card_sylow_modEq_one p C
  rw [P.card_eq_index_normalizer,← relIndex_mul_index h,relIndex,
    ← P.coe_coe,subgroupOf_normalizer_eq hp] at ha
  rw [(P.subtype hp).card_eq_index_normalizer] at hb
  simpa only [one_mul] using (hb.mul_right C.index).symm.trans ha

omit [Finite G] in
theorem double_orbit [IsPretransitive G X] (hp : p.Prime) (hc : Nat.card X = 2*p)
    {B : Subgroup G} (hb : ¬p ∣ B.index) (x : X) (hx : orbit B x ≠ Set.univ) :
    (orbit B x).ncard = p := by
  have hd : p ∣ (stabilizer G x).index := by rw [index_stabilizer_of_transitive,hc];simp
  have hu := hd.trans (index_dvd_of_le (inf_le_left : stabilizer G x ⊓ B ≤ stabilizer G x))
  rw [index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer] at hu
  have he := (hp.dvd_mul.mp hu).resolve_right hb
  have hl := Set.ncard_lt_card hx
  have hh : 0 < (orbit B x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  obtain ⟨a,ha⟩ := he
  have h2 : a < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    rw [mul_comm p 2] at this
    omega
  interval_cases a <;> simp at ha <;> omega

theorem sylow_double [IsPretransitive G X] [Fact p.Prime] (hp : 2 < p)
    (hc : Nat.card X = 2*p) (P : Sylow p G) (x : X) :
    (orbit P x).ncard = p := by
  apply double_orbit (Fact.out : p.Prime) hc P.not_dvd_index
  intro he
  obtain ⟨k,hk⟩ := P.isPGroup'.card_orbit x
  rw [he,Nat.card_coe_set_eq,Set.ncard_univ,hc] at hk
  rcases k with _ | k
  · rw [pow_zero] at hk;omega
  rw [pow_succ] at hk
  have hu := Nat.eq_of_mul_eq_mul_right (show 0 < p by omega) hk
  cases k with
  | zero => rw [pow_zero] at hu;omega
  | succ k =>
    have hd := dvd_pow_self p (Nat.succ_ne_zero k)
    rw [← hu] at hd
    have := Nat.le_of_dvd (by decide) hd
    omega

omit [Finite G] [Finite X] in
theorem conj_orbit_le (P : Sylow p G) (g : G) (x : X)
    {B : Subgroup G} (hb : (↑(g • P) : Subgroup G) ≤ B) :
    g • orbit P x ⊆ orbit B (g • x) := by
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  have ha : g * a.val * g⁻¹ ∈ B := hb ⟨a.val,a.property,rfl⟩
  refine ⟨⟨_,ha⟩,?_⟩
  change (g * a.val * g⁻¹) • (g • x) = g • (a.val • x)
  rw [← mul_smul,inv_mul_cancel_right,mul_smul]

theorem sylow_of_index [Fact p.Prime] {B : Subgroup G} (hb : ¬p ∣ B.index) :
    ∃ P : Sylow p G, (P : Subgroup G) ≤ B := by
  let Q : Sylow p B := Classical.arbitrary _
  have hn : ¬p ∣ ((Q : Subgroup B).map B.subtype).index := by
    rw [index_map_subtype]
    exact (Fact.out : p.Prime).not_dvd_mul Q.not_dvd_index hb
  exact ⟨(Q.isPGroup'.map _).toSylow hn,map_subtype_le _⟩

end HerzogSchonheim
