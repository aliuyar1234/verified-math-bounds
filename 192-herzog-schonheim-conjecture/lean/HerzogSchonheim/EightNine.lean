module

public import HerzogSchonheim.ThreeCycle
public import HerzogSchonheim.Projected
public import HerzogSchonheim.Uniform
import all HerzogSchonheim.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The two small degrees supported on two and three -/

public section
namespace HerzogSchonheim
open Finset Subgroup
open scoped Pointwise

private theorem tiny_divisor {k : ℕ} (hm : 7 ≤ k) (hd : k ∣ Nat.factorial 9)
    (h5 : ¬5 ∣ k) (h7 : ¬7 ∣ k) (h9 : ¬9 ∣ k) : 12 ∣ k ∨ (8 ∣ k ∧ ¬3 ∣ k) := by
  have hc : Nat.Coprime k (5*7) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7)).symm
  have hh : k ∣ 128 * 81 := hc.dvd_of_dvd_mul_left hd
  have he := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (by decide : Nat.Coprime 128 81)).mpr hh
  have ha : k.gcd 81 ∣ 3 := by
    have hu : ∀ a ∈ range 82, a ∣ 81 → ¬9 ∣ a → a ∣ 3 := by decide
    exact hu _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right _ (by decide))))
      (Nat.gcd_dvd_right _ _) (fun h => h9 (h.trans (Nat.gcd_dvd_left _ _)))
  have hb : k ∣ 384 := by
    conv_lhs => rw [← he]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) ha
  have ht : ∀ j ∈ Icc 7 384, j ∣ 384 → 12 ∣ j ∨ (8 ∣ j ∧ ¬3 ∣ j) := by decide +kernel
  exact ht _ (mem_Icc.mpr ⟨hm,Nat.le_of_dvd (by decide) hb⟩) hb

private theorem pair_small {n m : ℕ} (hn : 0 < n) (h30 : 30^8 ∣ n)
    (hm : m = 8 ∨ m = 9) : cost n {m,12} ≤ 1/6 := by
  have h12 := (by decide : 12 ∣ 30^8).trans h30
  have hd : m ∣ n := dvd_trans (by rcases hm with rfl | rfl <;> decide : m ∣ 30^8) h30
  have he := Exponents.cost_add_index (S := {12}) (d := id) hn m hd
  simp only [image_insert,image_singleton,id_eq,cost_one hn (Nat.lcm_dvd hd h12),cost_one hn h12] at he
  rcases hm with rfl | rfl <;> norm_num at he <;> linarith

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.eight_nine_cover (P : IsPartition H g)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {i : ι} (hi : (H i).index = 8 ∨ (H i).index = 9)
    (hn7 : ¬7 ∣ (H i).normalCore.index) :
    ∀ d ∈ indices H univ, ∃ t ∈ ({(H i).index,12} : Finset ℕ), t ∣ d := by
  have hn5 : ¬5 ∣ (H i).normalCore.index := fun h =>
    hn7 (active_image_interval (by decide : Nat.Prime 5) h (by omega) (by omega)
      (by decide) (by omega))
  intro d h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  by_cases hij : i = j
  · subst j
    exact ⟨_,mem_insert_self _ _,dvd_rfl⟩
  let B := H j ⊔ (H i).normalCore
  have he := project_disjoint (P.disjoint hij)
  have hB : B ≠ ⊤ := by
    intro ht
    exact Set.disjoint_left.mp he (mem_own H g i)
      (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
  have hk : B.index ∣ (H i).normalCore.index := index_dvd_of_le le_sup_right
  have hb : B.index ∣ (H j).index := index_dvd_of_le le_sup_left
  suffices hh : (H i).index ∣ B.index ∨ 12 ∣ B.index by
    rcases hh with hh | hh
    · exact ⟨_,mem_insert_self _ _,hh.trans hb⟩
    exact ⟨12,by simp,hh.trans hb⟩
  by_cases h9 : 9 ∣ B.index
  · exact .inl (by
      rcases hi with hi | hi
      · exact False.elim (eight_image_not_nine hG hi hn7 (h9.trans hk))
      rwa [hi])
  have ht := tiny_divisor (hG _ hB) ((hk.trans (H i).index_normalCore_dvd_factorial_index).trans
    (Nat.factorial_dvd_factorial (by omega))) (fun h => hn5 (h.trans hk))
      (fun h => hn7 (h.trans hk)) h9
  rcases ht with ht | ⟨h8,h3⟩
  · exact .inr ht
  rcases hi with hi | hi
  · exact .inl (by rwa [hi])
  have hnc : ¬(H i).index.Coprime B.index := not_coprime_of_disjoint he
  rw [hi] at hnc
  exact False.elim (hnc ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2))

theorem IsPartition.eight_nine (P : IsPartition H g)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {i : ι} (hi : (H i).index = 8 ∨ (H i).index = 9)
    {n : ℕ} (hn : 0 < n) (hd : Nat.card G ∣ n) (h30 : 30^8 ∣ n) (h7 : ¬7 ∣ n) :
    cost n (indices H univ) ≤ 1/6 := by
  have ht := P.eight_nine_cover hG hi
    (fun h => h7 (h.trans ((H i).normalCore.index_dvd_card.trans hd)))
  exact (cost_cover n ht).trans (pair_small hn h30 hi)

end HerzogSchonheim
