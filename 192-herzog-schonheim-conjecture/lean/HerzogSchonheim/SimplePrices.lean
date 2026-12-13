module

public import HerzogSchonheim.SmallTables
public import HerzogSchonheim.NearDegree
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # Comparisons of the two small simple orders, without naming a model -/

public section
namespace HerzogSchonheim.Exponents
open Finset
universe u v
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {n : ℕ}

omit [Fintype G] in
private theorem simple_core (A : Subgroup G) (ha : A ≠ ⊤) :
    A.normalCore.index = Nat.card G := by
  have he := (IsSimpleGroup.eq_bot_or_eq_top_of_normal A.normalCore).resolve_right
    (fun h => ha (top_unique (h.ge.trans A.normalCore_le)))
  rw [he,Subgroup.index_bot]

private theorem simple_min {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G)
    (A : Subgroup G) (ha : A ≠ ⊤) : p ≤ A.index :=
  hp.dvd_factorial.mp (hd.trans (by rw [← simple_core A ha];exact A.index_normalCore_dvd_factorial_index))

theorem simple60_theta (hG : Nat.card G = 60) (hn : 0 < n) (hd : 60 ∣ n) :
    Comparison.{u,v} (theta n) (fun _ : Subgroup G => 1) :=
  theta60 hG (simple_min (by decide : Nat.Prime 5) (by rw [hG];decide)) hn hd

theorem simple60_psi (hG : Nat.card G = 60) (hn : 0 < n) (hd : 60 ∣ n) (h7 : 70 ∣ n) :
    Comparison.{u,v} (psi n) (fun _ : Subgroup G => 1) :=
  psi60 hG (simple_min (by decide : Nat.Prime 5) (by rw [hG];decide)) hn hd h7

theorem simple168_list (hG : Nat.card G = 168) (A : Subgroup G) (ha : A ≠ ⊤) :
    A.index ∈ deg168 := by
  have hp : Nat.Prime 7 := by decide
  have hd : 7 ∣ Nat.card G := by rw [hG];decide
  have hl := simple_min hp hd
  have hn : A.index ≠ 12 := by
    intro he
    have hu := near_interval hp hl (A := A) (by rwa [simple_core A ha])
      (by omega) (by omega) (k := 11) (by decide) (by omega)
    rw [hG] at hu
    exact (by decide : ¬11 ∣ 168) hu
  have hm := A.index_dvd_card
  rw [hG] at hm
  have ht : ∀ i ∈ Icc 7 168, i ∣ 168 → i ≠ 12 → i ∈ deg168 := by unfold deg168;decide +kernel
  exact ht _ (mem_Icc.mpr ⟨hl A ha,Nat.le_of_dvd (by decide) hm⟩) hm hn

theorem simple168_psi (hG : Nat.card G = 168) (hn : 0 < n) (hd : 168 ∣ n) (h7 : 70 ∣ n) :
    Comparison.{u,v} (psi n) (fun _ : Subgroup G => 1) :=
  psi168 hG (simple168_list hG) hn hd h7

end HerzogSchonheim.Exponents
