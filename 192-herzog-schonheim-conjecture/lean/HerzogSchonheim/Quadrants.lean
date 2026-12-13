module

public import HerzogSchonheim.HalvesGap
import all HerzogSchonheim.HalfOrbit

/-! # A moving seven-group forces an overlap of at least seven -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G X Y : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [MulAction G Y]

omit [Finite G] in
theorem moving_large {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hg : IsPGroup p P)
    {x : X} (hx : x ∉ fixedPoints P X) : p ≤ (orbit P x).ncard := by
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (orbit P x)
  obtain ⟨k,hk⟩ := hg.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  cases k with
  | zero =>
    apply False.elim
    apply hx
    apply mem_fixedPoints_iff_card_orbit_eq_one.mpr
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hk,pow_zero]
  | succ k =>
    rw [hk]
    exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (by omega))

omit [Finite G] in
theorem quadrant {s t : Set X} (hs : s.ncard = t.ncard) (hn : Nat.card X = 2*s.ncard)
    {P : Subgroup G} (h1 : P ≤ stabilizer G s) (h2 : P ≤ stabilizer G t)
    {x : X} (hx : 7 ≤ (orbit P x).ncard) :
    7 ≤ (s ∩ t).ncard ∨ 7 ≤ (s ∩ tᶜ).ncard := by
  have hc {u : Set X} (h : P ≤ stabilizer G u) : P ≤ stabilizer G uᶜ := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [Set.smul_set_compl,mem_stabilizer_iff.mp (h hg)]
  have he (u v : Set X) (hu : P ≤ stabilizer G u) (hv : P ≤ stabilizer G v)
      (hx' : x ∈ u) (hx'' : x ∈ v) : 7 ≤ (u ∩ v).ncard := hx.trans
    (Set.ncard_le_ncard (Set.subset_inter (in_fixed_set hu hx') (in_fixed_set hv hx'')))
  by_cases h : x ∈ s
  · by_cases k : x ∈ t
    · exact .inl (he _ _ h1 h2 h k)
    exact .inr (he _ _ h1 (hc h2) h k)
  have he' (u v : Set X) : (u ∩ v).ncard + (u ∩ vᶜ).ncard = u.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard u v
  by_cases k : x ∈ t
  · have hh := he _ _ (hc h1) h2 h k
    rw [Set.inter_comm] at hh
    have hu := he' t s
    rw [Set.inter_comm t s] at hu
    have := he' s t
    omega
  have hh := he _ _ (hc h1) (hc h2) h k
  rw [Set.inter_comm] at hh
  have hu := he' tᶜ s
  rw [Set.inter_comm tᶜ s,Set.ncard_compl t] at hu
  have := he' s t
  omega

set_option maxHeartbeats 600000 in
omit [Finite X] in
theorem lift_pair_fix {p : ℕ} (hpr : p.Prime) (hl : 2 < p) {B : Subgroup G} {y : Y} {s : X}
    (hB : B ≤ stabilizer G s) (hC : B ≤ stabilizer G y)
    (hi : B.index = 2*(stabilizer G y).index) {P : Subgroup G} (hg : IsPGroup p P)
    (g : G) (hp : P ≤ stabilizer G (g • y)) : P ≤ stabilizer G (g • s) := by
  let K := B.map (MulAut.conj g).toMonoidHom
  have hK : K ≤ stabilizer G (g • y) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact map_mono hC
  have hL : K ≤ stabilizer G (g • s) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact map_mono hB
  have he : K.relIndex (stabilizer G (g • y)) = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (show (stabilizer G (g • y)).index ≠ 0 from
      index_ne_zero_of_finite))
    rw [relIndex_mul_index hK,index_stabilizer,orbit_smul,← index_stabilizer,← hi]
    exact B.index_map_equiv (MulAut.conj g)
  have hu : K.relIndex P ≤ 2 := (relIndex_le_of_le_right hp (by omega : K.relIndex
    (stabilizer G (g • y)) ≠ 0)).trans_eq he
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,hk⟩ := hg.exists_card_eq
  have hd := relIndex_dvd_card K P
  rw [hk] at hd
  have hco : Nat.Coprime (K.relIndex P) (p^k) :=
    (hpr.coprime_iff_not_dvd.mpr (by
      have : K.relIndex P ≠ 0 := index_ne_zero_of_finite
      exact fun h => hl.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero this) h).trans hu))).symm.pow_right k
  exact (relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hco dvd_rfl hd)).trans hL

end HerzogSchonheim
