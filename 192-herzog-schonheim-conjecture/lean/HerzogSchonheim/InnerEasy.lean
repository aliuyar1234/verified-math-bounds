module

public import HerzogSchonheim.CubeFactor
public import HerzogSchonheim.FinalReduction
public import HerzogSchonheim.FifteenPartner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inner density for the first four small actions and the prime degrees -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
variable {n p : ℕ}

def RowPsi (L : List ℕ) : Prop :=
  (∀ a ∈ L, a ∣ 210^8) ∧ Psi.checkList L 1 = true ∧
  Psi.valueList L 1 ≤ 121/200 * (16/77)

noncomputable instance (L : List ℕ) : Decidable (RowPsi L) := by unfold RowPsi;infer_instance

theorem Last.row {D : Finset ℕ} (h : Last n p) {L : List ℕ}
    (ht : RowPsi L) (hd : ∀ d ∈ D, 0 < d ∧ ByList L d) :
    density (psi n) D id ≤ 121/200 * rate n := by
  refine le_trans (b := density (psi n) L.toFinset id) ?_ ?_
  · apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hD,hx⟩
    obtain ⟨hp,a,ha,had⟩ := hd d hD
    exact ⟨a,List.mem_toFinset.mpr ha,pass_dvd (Nat.pos_of_dvd_of_pos had hp) hp had x hx⟩
  rw [Psi.psi_table h.ps _ (fun a ha => (ht.1 a ha).trans h.pad) ht.2.1]
  exact ht.2.2.trans (mul_le_mul_of_nonneg_left h.low_rate (by norm_num))

def ShiftPsi (L : List ℕ) : Prop :=
  (∀ a ∈ L, a*2 ∣ 210^8) ∧ Psi.checkList (L.map (· * 2)) 1 = true ∧
  2*Psi.valueList (L.map (· * 2)) 1 ≤ 121/200 * (16/77)

noncomputable instance (L : List ℕ) : Decidable (ShiftPsi L) := by unfold ShiftPsi;infer_instance

theorem Last.shift_row {D : Finset ℕ} (h : Last n p) {L : List ℕ}
    (ht : ShiftPsi L) (hd : ∀ d ∈ D, 0 < d ∧ ByList L d) :
    density (psi n) D id ≤ 121/200 * rate n := by
  refine le_trans (b := density (psi n) L.toFinset id) ?_ ?_
  · apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hD,hx⟩
    obtain ⟨hp,a,ha,had⟩ := hd d hD
    exact ⟨a,List.mem_toFinset.mpr ha,pass_dvd (Nat.pos_of_dvd_of_pos had hp) hp had x hx⟩
  have hh (a : ℕ) (ha : a ∈ L) : a * 2 ∣ n := (ht.1 a ha).trans h.pad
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
  linarith only [he,ht.2.2,h.low_rate]

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G}

structure Inside (n p : ℕ) (U : ι → Subgroup G) (g : ι → G) : Prop extends Last n p where
  hd : Nat.card G ∣ n
  min : ∀ A : Subgroup G, A ≠ ⊤ → 8 ≤ A.index
  part : IsPartition U g
  proper : ∀ i, U i ≠ ⊤

def InnerPrice (n : ℕ) (U : ι → Subgroup G) :=
  density (psi n) (indices U univ) id ≤ 121/200 * rate n

namespace Inside
variable (W : Inside n p U g)
include W

omit [Finite G] [Fintype ι] in
theorem sev (A : Subgroup G) (h : A ≠ ⊤) : 7 ≤ A.index := (by decide : 7 ≤ 8).trans (W.min A h)

omit [Finite G] [Fintype ι] in
theorem lower (i : ι) : 8 ≤ (U i).index := W.min _ (W.proper i)

theorem price {L : List ℕ} (ht : RowPsi L) (hh : ∀ i, ByList L (U i).index) : InnerPrice n U := by
  apply W.toLast.row ht
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact ⟨Nat.pos_of_ne_zero index_ne_zero_of_finite,hh i⟩

theorem prime_degree {i : ι} (hi : (U i).index.Prime) : InnerPrice n U := by
  have hp := W.lower i
  have h11 : 11 ≤ (U i).index := by
    by_contra! hh
    exact (by decide : ∀ q ∈ Ico 8 11, ¬Nat.Prime q) _ (mem_Ico.mpr ⟨hp,hh⟩) hi
  have ht := W.ps.2 _ ((U i).index_dvd_card.trans W.hd)
  have he : density (psi n) (indices U univ) id ≤ ((U i).index : ℚ)⁻¹ := by
    rw [← ht.2,← prob_pass ht.1]
    apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨d,hd,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    by_cases h : i = j
    · exact h.symm ▸ hx
    have hu := (hi.coprime_iff_not_dvd.not.mp (not_coprime_of_disjoint (W.part.disjoint h)))
    exact pass_dvd hi.pos (Nat.pos_of_ne_zero index_ne_zero_of_finite) (not_not.mp hu) x hx
  have hv := inv_anti₀ (by norm_num : (0:ℚ)<11) (show (11:ℚ) ≤ (U i).index by exact_mod_cast h11)
  unfold InnerPrice
  linarith only [he,hv,W.low_rate]

theorem eight {i : ι} (hi : (U i).index = 8) : InnerPrice n U := by
  have hf : ¬HasSevenFactor (U i) := by
    rintro ⟨A,_,ha,_⟩
    have := W.min A (by intro h;rw [h,index_top] at ha;omega)
    omega
  apply W.price (L := [8,28,70]) (by decide +kernel)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact full_eight_partner W.sev hi hf (W.part.disjoint h)

theorem nine {i : ι} (hi : (U i).index = 9) : InnerPrice n U := by
  apply W.price (L := [9,84]) (by decide +kernel)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact nine_partner hi (nine_active W.sev hi) (W.part.disjoint h)

theorem ten {i : ι} (hi : (U i).index = 10) (h7 : 7 ∣ (U i).normalCore.index) : InnerPrice n U := by
  apply W.price (L := [10,45,42]) (by decide +kernel)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact ten_partner hi h7 (W.part.disjoint h)

theorem fifteen {i : ι} (hi : (U i).index = 15) (h7 : 7 ∣ (U i).normalCore.index) : InnerPrice n U := by
  apply W.toLast.shift_row (L := [15,21,35]) (by decide +kernel)
  intro d hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  refine ⟨Nat.pos_of_ne_zero index_ne_zero_of_finite,?_⟩
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact fifteen_partner W.sev hi h7 (W.part.disjoint h)

end Inside
end HerzogSchonheim.Exponents

