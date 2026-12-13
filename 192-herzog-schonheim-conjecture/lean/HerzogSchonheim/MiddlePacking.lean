module

public import HerzogSchonheim.MiddleTree

/-! # Conditions on the part of a fiber that consists of whole inner cosets -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

structure Packing (n p : ℕ) (U : ι → Subgroup G) (g : ι → G) (β : ℚ) : Prop extends Last n p where
  low : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index
  noSeven : ∀ A : Subgroup G, A.index = 7 → ¬A.Normal
  noTen : NoPureTen G
  proper : ∀ i, U i ≠ ⊤
  supported : ∀ i, ∀ q : ℕ, q.Prime → q ∣ (U i).normalCore.index → q ∈ [2,3,5,7]
  disjoint : ∀ {i j : ι}, i ≠ j → Disjoint (g i • (U i : Set G)) (g j • (U j : Set G))
  nonneg : 0 ≤ β
  witness : ∀ i, Mark (U i) → 7 * ((U i).index:ℚ)⁻¹ ≤ β
  pair : ∀ i j t, Mark (U i) → ¬Mark (U j) → (U i).index = 7*t → ¬t.Coprime (U j).index

def Price (n : ℕ) (U : ι → Subgroup G) (β : ℚ) (a : Bool := false) :=
  Cost n a (indices U univ) (indices U (marked U)) β

namespace Packing
variable (W : Packing n p U g β)
include W

omit [Finite G] [Fintype ι] in
theorem lower (i : ι) : 7 ≤ (U i).index := W.low _ (W.proper i)

omit [Finite G] [Fintype ι] in
theorem factors (i : ι) (q : ℕ) (hq : q.Prime) (hd : q ∣ (U i).index) : q ∈ [2,3,5,7] :=
  W.supported i q hq (hd.trans (index_dvd_of_le (U i).normalCore_le))

omit [Finite G] [Fintype ι] in
theorem missing (i : ι) {q : ℕ} (hq : q.Prime) (hl : 7 < q) : ¬q ∣ (U i).normalCore.index := by
  intro hd
  have := W.supported i q hq hd
  simp at this
  omega

omit [Fintype ι] in
theorem shared (i j : ι) : ∃ q ∈ [2,3,5,7], q ∣ (U i).index ∧ q ∣ (U j).index := by
  have hn : ¬(U i).index.Coprime (U j).index := by
    by_cases h : i = j
    · subst j
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (W.lower _)) dvd_rfl dvd_rfl
    exact not_coprime_of_disjoint (W.disjoint h)
  obtain ⟨q,hq,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨q,W.factors i q hq hi,hi,hj⟩

theorem data : Data (indices U univ) (indices U (marked U)) β := by
  refine ⟨image_mono _ (subset_univ _),?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact (by decide : 0 < 7).trans_le (W.lower _)
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact W.factors _
  · intro d hd e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact W.shared _ _
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact W.witness _ (mem_filter.mp hi).2

theorem pay {R S : List ℕ} {T : Tree} {b : ℚ} (ht : T.check S b R = true) (hb : b ≤ β)
    (hu : ∀ i, ByList R (U i).index) (hs : ∀ i, Mark (U i) → ByList S (U i).index) :
    Price n U β := by
  apply Tree.sound W.toLast W.data hb ht
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact hu _
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact hs _ (mem_filter.mp hi).2

theorem basic {R : List ℕ} {T : Tree} (ht : T.check [7] 0 R = true) (hu : ∀ i, ByList R (U i).index) :
    Price n U β :=
  W.pay ht W.nonneg hu (fun _ h => ⟨7,by simp,h.dvd⟩)

theorem cover {R L miss : List ℕ} {T : Tree} {m : ℕ} (ht : T.check [7] 0 L = true)
    (hc : ∀ r ∈ R, 0 < r ∧ reach L miss [2,3,5,7] m 9 r = true)
    (hm : ∀ i, m ≤ (U i).index) (ho : ∀ i, (U i).index ∉ miss)
    (hu : ∀ i, ByList R (U i).index) : Price n U β := by
  apply W.basic ht
  intro i
  obtain ⟨r,hr,hd⟩ := hu i
  exact reach_sound (hc r hr).1 (hc r hr).2 (W.factors i) (hm i) (ho i) hd

end Packing
end HerzogSchonheim.Exponents.Middle

