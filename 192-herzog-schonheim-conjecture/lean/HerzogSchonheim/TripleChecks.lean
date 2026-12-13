module

public import HerzogSchonheim.PsiBranch
import Mathlib.Tactic.Linarith

/-! # Costs of the three support patterns at degree twenty-four -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Psi
open Finset
open scoped Classical
variable {d n : ℕ}

def CheckedTwo (p m : ℕ) (R miss L : List ℕ) : Prop :=
  (∀ a ∈ L, a * 2 ∣ 210^8*p) ∧ checkList (L.map (· * 2)) 1 = true ∧
  2 * valueList (L.map (· * 2)) 1 ≤ 121/200 * (16/77) ∧
  ∀ r ∈ R, 0 < r ∧ branch L miss [p,2,3,5,7] m 9 r = true

noncomputable instance (p m : ℕ) (R miss L : List ℕ) : Decidable (CheckedTwo p m R miss L) := by
  unfold CheckedTwo;infer_instance

theorem priceTwo {p m : ℕ} {R miss L : List ℕ} {D : Finset ℕ}
    (h : Last n p) (ht : CheckedTwo p m R miss L)
    (hd : ∀ d ∈ D, d ∣ n ∧ m ≤ d ∧ d ∉ miss ∧ ByList R d) :
    density (psi n) D id ≤ 121/200 * rate n := by
  refine le_trans (b := density (psi n) L.toFinset id) ?_ ?_
  · apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hD,hx⟩
    obtain ⟨hd,hm,ho,r,hr,hrd⟩ := hd d hD
    have hh := ht.2.2.2 r hr
    obtain ⟨a,ha,he⟩ := branch_sound (n := n) hh.1 hh.2 (h.smooth hd) hm ho
      (Nat.pos_of_dvd_of_pos hd h.pos) hrd
    exact ⟨a,List.mem_toFinset.mpr ha,he x hx⟩
  have hh (a : ℕ) (ha : a ∈ L) : a * 2 ∣ n := (ht.1 a ha).trans (padded h)
  have he := Psi.psi_table h.ps _ (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hh a ha) ht.2.1
  have he' : density (psi n) (L.map (· * 2)).toFinset id =
      density (psi n) L.toFinset (fun i => id i * 2) := by
    simp only [density,List.mem_toFinset,List.mem_map,id_eq,exists_exists_and_eq_and]
  have h2 := h.ps.2 _ ((by decide : 2 ∣ 210^8).trans h.pad)
  rw [he',density_shift (psi n) L.toFinset id (by decide : 0 < 2)
    (fun i hi => ⟨Nat.pos_of_dvd_of_pos ((dvd_mul_right _ _).trans (hh i (List.mem_toFinset.mp hi))) h.pos,
      (h.ps.2 _ (hh i (List.mem_toFinset.mp hi))).1⟩) h2.1,h2.2] at he
  norm_num at he
  linarith only [he,ht.2.2.1,h.low_rate]


set_option maxHeartbeats 40000000

theorem triple_even : ∀ p ∈ [11,13,17,19,23], Checked p 21 [8,28,70,18] []
    [24,28,32,36,40,54,8*p,18*p] := by decide +kernel

theorem triple_three : ∀ p ∈ [11,13,17,19,23], CheckedTwo p 21 [24,84,210,9] []
    [24,27,36,45,63,9*p] := by decide +kernel

theorem triple_mixed : ∀ p ∈ [11,13,17,19,23],
    CheckedTwo p 21 [24,40,56,8*p,28,70,18,45,63,9*p] []
      [24,28,36,40,45,54,63,8*p,9*p] := by decide +kernel

end HerzogSchonheim.Exponents.Psi
