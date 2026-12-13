module

public import HerzogSchonheim.InnerNear
import Mathlib.Tactic.Linarith

/-! # The common stabilizer degree at twice the largest prime -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} (W : Inside n p U g)
include W

omit [Finite G] in
theorem all_p (hp : ∀ i, p ∣ (U i).index) : InnerPrice n U := by
  have ht : ∀ q ∈ [11,13,17,19,23], Psi.Checked q 1 [q] [] [q] := by decide +kernel
  exact W.checked (ht _ W.mem) (fun j => (by decide : 1 ≤ 8).trans (W.lower j))
    fun j => ⟨p,by simp,hp j⟩

omit [Fintype ι] in
theorem multiples {k : ι} (hk : ¬p ∣ (U k).index) {j : ι} (hj : p ∣ (U j).index) :
    ByList [2*p,3*p,5*p,7*p] (U j).index := by
  obtain ⟨q,hq,hq',hu,hv⟩ := W.shared (j := j) (k := k)
  have he : q ≠ p := fun e => hk (e ▸ hv)
  have hd := ((Nat.coprime_primes hq W.prime).mpr he).mul_dvd_of_dvd_of_dvd hu hj
  refine ⟨q*p,?_,hd⟩
  simp at hq' ⊢
  rcases hq' with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | simp

set_option maxHeartbeats 9000000 in
theorem double {i : ι} (hi : (U i).index = 2*p) (hm : ∀ j, 2*p ≤ (U j).index) :
    InnerPrice n U := by
  by_cases hp : ∀ j, p ∣ (U j).index
  · exact W.all_p hp
  push Not at hp
  obtain ⟨k,hk⟩ := hp
  obtain ⟨C,hC,_,hc,hdiv⟩ := double_partner W.prime ((by decide : 2 < 7).trans W.large)
    (fun V hV => (by decide : 2 < 8).trans_le (W.min V hV)) hi
  have hh (j : ι) : ByList [2*p,3*p,5*p,7*p] (U j).index ∨ C.index ∣ (U j).index := by
    by_cases hj : p ∣ (U j).index
    · exact .inl (W.multiples hk hj)
    exact .inr (hdiv _ _ _ (W.part.disjoint (show i ≠ j by rintro rfl;rw [hi] at hj;exact hj (dvd_mul_left _ _))) hj)
  have he : C.index = p+1 ∨ 23 ≤ C.index := by
    have := W.min C hC
    have hp := W.mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    unfold Nat.ModEq at hc
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> omega
  rcases he with he | he
  · have ht : ∀ q ∈ [11,13,17,19,23], Psi.Checked q (2*q)
        [q+1,2*q,3*q,5*q,7*q] [] [2*q,3*q,2*(q+1),3*(q+1)] := by decide +kernel
    apply W.checked (ht _ W.mem) hm
    intro j
    rcases hh j with ⟨a,ha,hd⟩|hd
    · exact ⟨a,List.mem_cons_of_mem _ ha,hd⟩
    exact ⟨p+1,by simp,he ▸ hd⟩
  let L := [2*p,3*p]
  have ht : ∀ q ∈ [11,13,17,19,23], Psi.checkList [2*q,3*q] 1 = true ∧
      Psi.valueList [2*q,3*q] 1 ≤ 2/33 ∧
      (∀ a ∈ [2*q,3*q], a ∣ 210^8*q) ∧
      ∀ a ∈ [2*q,3*q,5*q,7*q], Psi.branch [2*q,3*q] [] [q,2,3,5,7] 1 1 a = true := by decide +kernel
  obtain ⟨ht1,ht2,ht3,ht4⟩ := ht p W.mem
  have hv := W.ps.2 _ (C.index_dvd_card.trans W.hd)
  have hL : density (psi n) (indices U univ) id ≤ density (psi n) L.toFinset id + (C.index:ℚ)⁻¹ := by
    rw [← hv.2,← prob_pass hv.1,density,density,← avg_add]
    apply avg_mono
    intro x
    have hu : (∃ d ∈ indices U univ, Pass (psi n) (id d) x) →
        (∃ a ∈ L.toFinset, Pass (psi n) (id a) x) ∨ Pass (psi n) C.index x := by
      rintro ⟨d,hd,hx⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hd
      have hp : 0 < (U j).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
      rcases hh j with ⟨a,ha,hy⟩ | hy
      · obtain ⟨b,hb,hb'⟩ := Psi.branch_sound (n := n) (Nat.pos_of_dvd_of_pos hy hp) (ht4 a ha)
          (W.smooth ((U j).index_dvd_card.trans W.hd)) hp (by simp) hp hy
        exact .inl ⟨b,List.mem_toFinset.mpr hb,hb' x hx⟩
      exact .inr (pass_dvd (by omega) hp hy x hx)
    refine (flag_mono hu).trans ?_
    generalize (∃ a ∈ L.toFinset, Pass (psi n) (id a) x) = H
    generalize (Pass (psi n) C.index x) = K
    by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]
  rw [Psi.psi_table W.ps L (fun a ha => (ht3 a ha).trans (Psi.padded W.toLast)) ht1] at hL
  have hu := inv_anti₀ (by norm_num : (0:ℚ)<23) (show (23:ℚ) ≤ C.index by exact_mod_cast he)
  refine hL.trans ?_
  unfold L
  linarith only [hu,W.low_rate,ht2]

end HerzogSchonheim.Exponents.Inside

