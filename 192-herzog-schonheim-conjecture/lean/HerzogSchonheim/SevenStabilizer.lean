module

public import HerzogSchonheim.SevenNormalizer

/-! # Index two is impossible over the permutation kernel on at most eight moving blocks -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Finset
open scoped Classical
variable {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]

theorem no_two_moving (hc : Nat.card X ≤ 10) {s : Finset X} (hs : s.card ≤ 8)
    {M : Subgroup (Perm X)} (hM : ∀ t ∈ M, t.support ⊆ s ∧ sign t = 1)
    (h7 : 7 ∣ Nat.card M) (U : Subgroup M) : U.index ≠ 2 := by
  intro hu
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P := Classical.arbitrary (Sylow 7 M)
  let N := normalizer (P : Set M)
  have he := seven_normalizer hc hs M hM h7 P
  have hn : U.Normal := normal_of_index_eq_two hu
  have hh : U.relIndex N = 1 := Nat.eq_one_of_dvd_coprimes
    (show Nat.Coprime U.index (Nat.card N) by rw [hu];exact Nat.prime_two.coprime_iff_not_dvd.mpr he)
    (relIndex_dvd_index_of_normal _ _) (relIndex_dvd_card _ _)
  have hv := over_normalizer P (relIndex_eq_one.mp hh)
  rw [hu] at hv
  contradiction

omit [Finite G] in
theorem even_image (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (f : G →* Perm X) (x : G) : sign (f x) = 1 := by
  let D := (alternatingGroup X).comap f
  have hd : D.index ∣ 2 := by
    by_cases h : Nontrivial X
    · have h1 := (alternatingGroup X).index_comap f
      unfold D
      rw [h1]
      exact (relIndex_dvd_index_of_normal _ _).trans (dvd_of_eq alternatingGroup.index_eq_two)
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    have hu : D = ⊤ := top_unique fun g _ => by
      change f g ∈ alternatingGroup X
      rw [Subsingleton.elim (f g) 1]
      exact one_mem _
    rw [hu,index_top];decide
  have he : D = ⊤ := by
    by_contra ht
    have := hG _ ht
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  exact mem_alternatingGroup.mp (show x ∈ D by rw [he];trivial)

omit [Finite G] in
theorem no_two_over_kernel (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (f : G →* Perm X) (hc : Nat.card X ≤ 10) {s : Finset X} (hs : s.card ≤ 8)
    {D : Subgroup G} (hm : ∀ g ∈ D, (f g).support ⊆ s)
    (h7 : 7 ∣ f.ker.index) (hd : ¬7 ∣ D.index) (hk : f.ker ≤ D)
    {U : Subgroup G} (hu : f.ker ≤ U) : U.relIndex D ≠ 2 := by
  let F := f.comp D.subtype
  have he : F.ker = f.ker.subgroupOf D := rfl
  have hi : 7 ∣ Nat.card F.range := by
    rw [← index_ker,he]
    rw [← relIndex_mul_index hk] at h7
    exact ((by decide : Nat.Prime 7).dvd_mul.mp h7).resolve_right hd
  have hM : ∀ t ∈ F.range, t.support ⊆ s ∧ sign t = 1 := by
    rintro _ ⟨g,rfl⟩
    exact ⟨hm g g.property,even_image hG f g⟩
  have hle : F.rangeRestrict.ker ≤ U.subgroupOf D := by
    rw [MonoidHom.ker_rangeRestrict,he]
    exact fun _ h => hu h
  have hh := no_two_moving hc hs hM hi ((U.subgroupOf D).map F.rangeRestrict)
  rwa [index_map_eq _ F.rangeRestrict_surjective hle] at hh

end HerzogSchonheim
