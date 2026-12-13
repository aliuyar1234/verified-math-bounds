module

public import HerzogSchonheim.Reduction
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Excluding a disjoint pair of indices six and eight

The degree-eight stabilizer must split the six points into two triples.
A triple orbit of length eight either contains complementary triples,
giving a smaller action, or leaves four of the twenty triples outside
the orbit and its complementary orbit.
-/

public section
namespace HerzogSchonheim
open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]

omit [Finite G] in
private theorem triple_orbit (hG : MinFive G) (hx : Nat.card X = 6)
    (s : Set X) (hs : s.ncard = 3) : 5 ≤ (orbit G s).ncard := by
  rw [← index_stabilizer]
  apply hG
  intro ht
  obtain ⟨x, h⟩ := (Set.ncard_pos (s := s)).mp (by omega)
  have he : s = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨a, rfl⟩ := exists_smul_eq G x y
    have ha : a • s = s := mem_stabilizer_iff.mp (by rw [ht]; trivial)
    exact ha ▸ (show a • x ∈ a • s from ⟨x, h, rfl⟩)
  rw [he, Set.ncard_univ] at hs
  omega

private theorem eq_eight_of_dvd {m : ℕ} (hm : 5 ≤ m) (hd : m ∣ 8) : m = 8 := by
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · simp at hk
  · simpa using hk.symm
  · have h : 5 * 2 ≤ 8 := hk.symm ▸ Nat.mul_le_mul hm (by omega : 2 ≤ k.succ.succ)
    exact absurd h (by decide)

private theorem no_triple_orbit_eight (hG : MinFive G) (hx : Nat.card X = 6)
    (s : Set X) (hs : s.ncard = 3) (he : (orbit G s).ncard = 8) : False := by
  classical
  have hn : s ≠ sᶜ := by
    obtain ⟨x, h⟩ := (Set.ncard_pos (s := s)).mp (by omega)
    exact fun e => (show x ∉ sᶜ from fun h' => h' h) (e ▸ h)
  have hsc : sᶜ.ncard = 3 := by rw [Set.ncard_compl, hx, hs]
  let Z : Set (Set X) := {s, sᶜ}
  have pair_mem (a : G) : a ∈ stabilizer G Z ↔ a • s = s ∨ a • s = sᶜ := by
    rw [mem_stabilizer_iff]
    constructor
    · intro h
      have hh : a • s ∈ a • Z := ⟨s, by simp [Z], rfl⟩
      rw [h] at hh
      exact hh
    · intro h
      simp only [Z, Set.smul_set_insert, Set.smul_set_singleton, Set.smul_set_compl]
      rcases h with h | h
      · rw [h]
      · rw [h, compl_compl, Set.pair_comm]
  have hproper : stabilizer G Z ≠ ⊤ := by
    intro ht
    have sub : orbit G s ⊆ Z := by
      rintro _ ⟨a, rfl⟩
      exact (pair_mem a).mp (by rw [ht]; trivial)
    have hle := Set.ncard_le_ncard sub
    rw [he, show Z.ncard = 2 from Set.ncard_pair hn] at hle
    omega
  have incl : stabilizer G s ≤ stabilizer G Z := fun a ha =>
    (pair_mem a).mpr (.inl (mem_stabilizer_iff.mp ha))
  have h8 : (stabilizer G s).index = 8 := (index_stabilizer G s).trans he
  have h8' := eq_eight_of_dvd (hG _ hproper)
    (h8 ▸ Subgroup.index_dvd_of_le incl)
  have hnc : sᶜ ∉ orbit G s := by
    rintro ⟨a, ha⟩
    have hlt : stabilizer G s < stabilizer G Z := by
      refine lt_of_le_not_ge incl (fun h => hn ?_)
      exact (mem_stabilizer_iff.mp (h ((pair_mem a).mpr (.inr ha)))).symm.trans ha
    have := Subgroup.index_strictAnti hlt
    omega
  have hd : Disjoint (orbit G s) (orbit G sᶜ) := by
    exact Set.disjoint_left.mpr fun _ h h' => hnc (mem_orbit_trans (mem_orbit_symm.mp h') h)
  have he' : (orbit G sᶜ).ncard = 8 := by
    have h : stabilizer G sᶜ = stabilizer G s := by
      ext a
      simp only [mem_stabilizer_iff, Set.smul_set_compl, compl_inj_iff]
    rw [← index_stabilizer, h, h8]
  let T := {t : Set X | t.ncard = 3}
  have hT : T.ncard = 20 := by
    simpa [T, Set.ncard_univ, hx, show Nat.choose 6 3 = 20 by decide] using Set.ncard_powerset_ncard (Set.finite_univ (α := X)) 3
  have hsub {t : Set X} (ht : t.ncard = 3) : orbit G t ⊆ T := by
    rintro _ ⟨a, rfl⟩
    exact (Set.ncard_smul_set a t).trans ht
  let R := T \ (orbit G s ∪ orbit G sᶜ)
  have hc : R.ncard = 4 := by
    have hu := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset (hsub hs) (hsub hsc))
    rw [Set.ncard_union_eq hd, he, he', hT] at hu
    exact Nat.add_right_cancel (show R.ncard + (8 + 8) = 4 + (8 + 8) from hu)
  obtain ⟨t, ht⟩ := (Set.ncard_pos (s := R)).mp (by omega)
  have sub : orbit G t ⊆ R := by
    intro u hu
    refine ⟨hsub ht.1 hu, ?_⟩
    rintro (h | h)
    · exact ht.2 (.inl (mem_orbit_trans (mem_orbit_symm.mp hu) h))
    · exact ht.2 (.inr (mem_orbit_trans (mem_orbit_symm.mp hu) h))
  have := (triple_orbit hG hx t ht.1).trans (Set.ncard_le_ncard sub)
  omega

theorem no_six_eight (hG : MinFive G) {A B : Subgroup G} (ha : A.index = 6)
    (hb : B.index = 8) {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    False := by
  let x : G ⧸ A := QuotientGroup.mk (1 : G)
  have hx : Nat.card (G ⧸ A) = 6 := ha
  let s := orbit B x
  have hnt : s ≠ Set.univ := by
    intro h
    have hm : (QuotientGroup.mk (b⁻¹ * a) : G ⧸ A) ∈ s := h.ge (Set.mem_univ _)
    obtain ⟨k, hk⟩ := hm
    change (QuotientGroup.mk (k.val * 1) : G ⧸ A) = _ at hk
    have hmem := QuotientGroup.eq.mp hk.symm
    rw [mul_inv_rev, inv_inv, mul_one, mul_assoc] at hmem
    exact Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr hmem) ⟨k.val, k.property, rfl⟩
  have hpos : 0 < s.ncard := (Set.ncard_pos).mpr ⟨x, mem_orbit_self x⟩
  have hlt := (Set.ncard_lt_card hnt).trans_eq hx
  have hdvd : 6 ∣ s.ncard * 8 := by
    have h6 := index_stabilizer_of_transitive G x
    rw [hx] at h6
    rw [← h6, ← hb, show s.ncard = (stabilizer G x).relIndex B by
      rw [Subgroup.relIndex, stabilizer_subgroupOf, index_stabilizer], ← Subgroup.index_inf]
    exact Subgroup.index_dvd_of_le inf_le_left
  have hs : s.ncard = 3 := by omega
  have hle : B ≤ stabilizer G s := by
    intro k hk
    apply mem_stabilizer_iff.mpr
    exact smul_orbit (⟨k, hk⟩ : B) x
  have hv : (stabilizer G s).index ∣ 8 := hb ▸ Subgroup.index_dvd_of_le hle
  rw [index_stabilizer] at hv
  exact no_triple_orbit_eight hG hx s hs (eq_eight_of_dvd (triple_orbit hG hx s hs) hv)

end HerzogSchonheim
