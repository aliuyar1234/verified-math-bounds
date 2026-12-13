module

public import HerzogSchonheim.SevenCut
public import HerzogSchonheim.InnerPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The whole family in the presence of a fourteen-point action -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} (W : Inside n p U g)
include W

omit [Finite G] [Fintype ι] in
theorem proj_min {i : ι} (j : ι) :
    8 ≤ (U j ⊔ (U i).normalCore).index := by
  by_cases h : i = j
  · subst j
    rw [sup_of_le_left (U i).normalCore_le]
    exact W.lower i
  apply W.min
  intro he
  exact Set.disjoint_left.mp (project_disjoint (W.part.disjoint h)) (mem_own U g i)
    (by rw [he,mem_leftCoset_iff];trivial)

omit [Fintype ι] in
theorem proj_price {i : ι} (h0 : ¬p ∣ (U i).normalCore.index) {j : ι} (h7 : 7 ∣ (U j).index) :
    ∃ a ∈ [14,21], Implies (psi n) (U j).index a := by
  let k := (U j ⊔ (U i).normalCore).index
  have hh : k ∣ (U j).index := index_dvd_of_le le_sup_left
  have hk : ¬p ∣ k := fun he => h0 (he.trans (index_dvd_of_le le_sup_right))
  have hl : 8 ≤ k := W.proj_min j
  let t := k.lcm 7
  have ht : t ∣ (U j).index := Nat.lcm_dvd hh h7
  have ha : k ∣ t := Nat.dvd_lcm_left _ _
  have hd := ht.trans ((U j).index_dvd_card.trans W.hd)
  have hc : ¬p ∣ t := fun e => by
    have := (W.prime.dvd_mul.mp (e.trans (Nat.lcm_dvd_mul _ _))).resolve_left hk
    have := Nat.le_of_dvd (by decide : 0 < 7) this
    have := W.large;omega
  have hp := Nat.pos_of_dvd_of_pos hd W.pos
  have he : 8 ≤ t := hl.trans (Nat.le_of_dvd hp ha)
  have hs (q : ℕ) (hq : q.Prime) (hq' : q ∣ t) : q ∈ [2,3,5,7] :=
    (List.mem_cons.mp (W.smooth hd q hq hq')).resolve_left (fun h => hc (h ▸ hq'))
  obtain ⟨a,ha,hy⟩ := Psi.branch_sound (n := n) (L := [14,21]) (miss := []) (m := 8) (k := 3)
    (by decide : 0 < 7) (by decide +kernel) hs he (by simp) hp (Nat.dvd_lcm_right k 7)
  exact ⟨a,ha,fun x hx => hy x (pass_dvd hp (Nat.pos_of_ne_zero index_ne_zero_of_finite) ht x hx)⟩

theorem fourteen {i : ι} (hi : (U i).index = 14) (h0 : ¬p ∣ (U i).normalCore.index) :
    InnerPrice n U := by
  have h11 : ¬11 ∣ (U i).normalCore.index := by
    intro h
    have hh := W.smooth ((U i).normalCore.index_dvd_card.trans W.hd) 11 (by decide) h
    simp at hh
    exact h0 (hh ▸ h)
  obtain ⟨v,hv,hv',hc⟩ := large_cut W.min hi h11
  let D := indices U univ
  have hh (d : ℕ) (hd : d ∈ D) :
      (∃ a ∈ [14,21], Implies (psi n) d a) ∨ Implies (psi n) d v := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    by_cases h7 : 7 ∣ (U j).index
    · exact .inl (W.proj_price h0 h7)
    have hne : i ≠ j := by rintro rfl;omega
    exact .inr (fun x => pass_dvd (Nat.pos_of_dvd_of_pos hv' Nat.card_pos)
      (Nat.pos_of_ne_zero index_ne_zero_of_finite) (hc _ _ _ (W.part.disjoint hne) h7) x)
  rcases hv with rfl | hv
  · have hh' : density (psi n) D id ≤ density (psi n) ([14,21,30] : List ℕ).toFinset id := by
      apply avg_mono
      intro x
      refine flag_mono ?_
      rintro ⟨d,hd,hx⟩
      rcases hh d hd with ⟨a,ha,hy⟩ | hy
      · exact ⟨a,by simp at ha ⊢;tauto,hy _ hx⟩
      exact ⟨30,by simp,hy _ hx⟩
    rw [Psi.psi_table W.ps _ (fun a h =>
      ((by decide : ∀ a ∈ [14,21,30], a ∣ 210^8) a h).trans W.pad) (by decide +kernel)] at hh'
    exact hh'.trans ((by decide +kernel : Psi.valueList [14,21,30] 1 ≤ 121/200*(16/77)).trans
      (mul_le_mul_of_nonneg_left W.low_rate (by norm_num)))
  have hh' : density (psi n) D id ≤ density (psi n) ([14,21] : List ℕ).toFinset id + (v:ℚ)⁻¹ := by
    have h := W.ps.2 _ (hv'.trans W.hd)
    rw [← h.2,← prob_pass h.1,density,density,← avg_add]
    apply avg_mono
    intro x
    have hu : (∃ d ∈ D, Pass (psi n) (id d) x) →
        (∃ a ∈ ([14,21] : List ℕ).toFinset, Pass (psi n) (id a) x) ∨ Pass (psi n) v x := by
      rintro ⟨d,hd,hx⟩
      rcases hh d hd with ⟨a,ha,hy⟩ | hy
      · exact .inl ⟨a,List.mem_toFinset.mpr ha,hy _ hx⟩
      exact .inr (hy _ hx)
    refine (flag_mono hu).trans ?_
    generalize (∃ a ∈ ([14,21] : List ℕ).toFinset, Pass (psi n) (id a) x) = H
    generalize (Pass (psi n) v x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  rw [Psi.psi_table W.ps _ (fun a h =>
    ((by decide : ∀ a ∈ [14,21], a ∣ 210^8) a h).trans W.pad) (by decide +kernel)] at hh'
  have hu := inv_anti₀ (by norm_num : (0:ℚ)<36) (show (36:ℚ) ≤ v by exact_mod_cast hv)
  refine hh'.trans ?_
  linarith only [hu,W.low_rate,(by decide +kernel : Psi.valueList [14,21] 1 = 2/21)]

end HerzogSchonheim.Exponents.Inside

