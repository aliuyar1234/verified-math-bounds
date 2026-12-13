module

public import HerzogSchonheim.PsiBranch
public import HerzogSchonheim.NineActive
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Restrictions on the actions of degrees 18 and 20 -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n q : ℕ} (W : Inside n q H g)
include W

omit [Fintype ι] in
theorem not_primitive {A : Subgroup G} {p : ℕ}
    (hc : A.index = 12 ∧ p = 5 ∨ (A.index = 18 ∨ A.index = 20) ∧ p = 7)
    (h0 : ¬q ∣ A.normalCore.index) (ha : p ∣ A.normalCore.index) (hpr : IsPreprimitive G (G ⧸ A)) : False := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = A.index := rfl
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : p.Prime := by rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have ht := two_of_subdegrees (G := G) (p := p) (x := x) hp (by rw [he];rcases hc with ⟨h,rfl⟩ | ⟨h | h,rfl⟩ <;> rw [h] <;> decide) (by rwa [he]) (by omega)
  obtain ⟨s,_,hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 2 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ];omega)
  have hd : (stabilizer G s).index ∣ A.normalCore.index := by
    apply index_dvd_of_le
    rw [A.normalCore_eq_ker]
    intro k hk
    have hfix (y : X) : k • y = y := Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y
    apply mem_stabilizer_iff.mpr
    change (fun y => k • y) '' s = s
    simp [hfix]
  rw [index_of_set (by rwa [hs]),hs,hx] at hd
  have hq (r : ℕ) (hr : Nat.Prime r) (hl : 7 < r) (hd' : r ∣ A.normalCore.index) : False := by
    have hh := W.smooth (A.normalCore.index_dvd_card.trans W.hd) r hr hd'
    have hnr : r ≠ q := fun e => h0 (e ▸ hd')
    simp at hh
    omega
  rcases hc with ⟨h,_⟩ | ⟨h | h,_⟩ <;> rw [h] at hd
  · exact hq 11 (by decide) (by decide) (dvd_trans (by decide) hd)
  · exact hq 17 (by decide) (by decide) (dvd_trans (by decide) hd)
  exact hq 19 (by decide) (by decide) (dvd_trans (by decide) hd)

omit [Fintype ι] in
theorem pair_blocks {B : Subgroup G} (hb : B.index = 18 ∨ B.index = 20)
    (h0 : ¬q ∣ B.normalCore.index) (ha : 7 ∣ B.normalCore.index) :
    ∃ C : Subgroup G, B ≤ C ∧ 2*C.index = B.index := by
  have hn : B ≠ ⊤ := by intro h;rw [h,index_top] at hb;omega
  have : Nontrivial (G ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < B.index by omega)
  have hnc : ¬IsCoatom B := by
    intro h
    apply W.not_primitive (.inr ⟨hb,rfl⟩) h0 ha
    rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ B),
      stabilizer_quotient]
  unfold IsCoatom at hnc
  push Not at hnc
  obtain ⟨C,hC,hne⟩ := hnc hn
  have hl := W.min _ hne
  have hd := index_dvd_of_le hC.le
  have hh := index_strictAnti hC
  have ht : ∀ a ∈ Icc 7 19, ∀ b ∈ [18,20], a ∣ b → a < b → 2*a = b := by decide
  exact ⟨C,hC.le,ht _ (mem_Icc.mpr (by omega)) _ (by simpa using hb) hd hh⟩


omit [Finite G] in
theorem checked {m : ℕ} {R L : List ℕ} (ht : Psi.Checked q m R [] L)
    (hm : ∀ i, m ≤ (H i).index) (hr : ∀ i, ByList R (H i).index) : InnerPrice n H := by
  apply Psi.price W.toLast ht
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact ⟨(H i).index_dvd_card.trans W.hd,hm i,by simp,hr i⟩

theorem sixteen {i : ι} (hi : (H i).index = 16) (ha : 7 ∣ (H i).normalCore.index)
    (hm : ∀ j, 16 ≤ (H j).index) : InnerPrice n H := by
  by_cases hp : IsPreprimitive G (G ⧸ H i)
  · apply W.checked (Psi.at16 q W.mem) hm
    intro j
    simp [ByList,or_and_right,exists_or]
    by_cases h : i = j
    · subst j;omega
    exact primitive_sixteen hi ha hp (W.part.disjoint h)
  apply W.checked (Psi.blocks16 q W.mem) hm
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact sixteen_blocks W.sev hi hp (W.part.disjoint h)

theorem eighteen {i : ι} (hi : (H i).index = 18) (h0 : ¬q ∣ (H i).normalCore.index)
    (ha : 7 ∣ (H i).normalCore.index) (hm : ∀ j, 18 ≤ (H j).index) : InnerPrice n H := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) h0 ha
  apply W.checked (Psi.at18 q W.mem) hm
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact eighteen_blocks W.sev hi hC (by omega) (W.part.disjoint h)

theorem twenty {i : ι} (hi : (H i).index = 20) (h0 : ¬q ∣ (H i).normalCore.index)
    (ha : 7 ∣ (H i).normalCore.index) (hm : ∀ j, 20 ≤ (H j).index) : InnerPrice n H := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inr hi) h0 ha
  apply W.checked (Psi.at20 q W.mem) hm
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact twenty_blocks W.sev hi hC (by omega) ha (W.part.disjoint h)

end HerzogSchonheim.Exponents.Inside
