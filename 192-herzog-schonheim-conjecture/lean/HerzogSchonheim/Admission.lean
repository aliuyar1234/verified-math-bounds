module

public import HerzogSchonheim.OrbitTotal
public import HerzogSchonheim.InnerDouble

/-! # The short additive tests at eleven and thirteen -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {n : ℕ}

def elevenSet (m : ℕ) : Prop :=
  m = 0 ∨ m = 11 ∨ m = 12 ∨ (22 ≤ m ∧ m ≤ 25) ∨ (33 ≤ m ∧ m ≤ 37) ∨ 43 ≤ m

def thirteenSet (m : ℕ) : Prop :=
  m = 0 ∨ (13 ≤ m ∧ m ≤ 16) ∨ (26 ≤ m ∧ m ≤ 32) ∨ 39 ≤ m

theorem Last.eleven (W : Last n 11) : DegreeTest elevenSet n 11 := by
  refine ⟨by left;rfl,?_,by unfold elevenSet;omega,?_⟩
  · intro a b ha hb
    unfold elevenSet at *
    omega
  intro a ha hd he
  have hh (q : ℕ) (hq : q.Prime) (hl : 11 < q) : ¬q ∣ a := by
    intro h
    have := W.smooth hd q hq h
    simp at this
    omega
  have h13 := hh 13 (by decide) (by decide)
  have h17 := hh 17 (by decide) (by decide)
  have h19 := hh 19 (by decide) (by decide)
  unfold elevenSet at he ⊢
  omega

theorem Last.thirteen (W : Last n 13) : DegreeTest thirteenSet n 13 := by
  refine ⟨by left;rfl,?_,by unfold thirteenSet;omega,?_⟩
  · intro a b ha hb
    unfold thirteenSet at *
    omega
  intro a ha hd he
  have h11 : ¬11 ∣ a := fun h => (by decide : 11 ∉ [13,2,3,5,7]) (W.smooth hd _ (by decide) h)
  have h17 : ¬17 ∣ a := fun h => (by decide : 17 ∉ [13,2,3,5,7]) (W.smooth hd _ (by decide) h)
  unfold thirteenSet at he ⊢
  omega

theorem action_lower {p : ℕ} (hp : Nat.Prime p) {A C : Subgroup G} (h : A ≤ C)
    (ha : p ∣ A.normalCore.index) (hc : ¬p ∣ C.normalCore.index) :
    p*C.index ≤ A.index := by
  let F := primeKernel p G
  have hl : F ≤ C := (prime_le_residual hp hc).trans C.normalCore_le
  have hf : A.subgroupOf F ≠ ⊤ := by
    intro ht
    have hu : F ≤ A := relIndex_eq_one.mp (index_eq_one.mpr ht)
    exact primeKernel_index (G := G) hp (ha.trans (index_dvd_of_le (normal_le_normalCore.mpr hu)))
  have hh : p ≤ A.relIndex C := (primeKernel_min hp _ hf).trans
    (relIndex_le_of_le_right hl index_ne_zero_of_finite)
  exact (Nat.mul_le_mul_right _ hh).trans_eq (relIndex_mul_index h)

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem Inside.active_small {U : ι → Subgroup G} {g : ι → G}
    {p : ℕ} (W : Inside n p U g) {i : ι} (hi : (U i).index < 8*p)
    (ha : p ∣ (U i).normalCore.index) (j : ι) : p ∣ (U j).normalCore.index := by
  by_contra hn
  let C := U i ⊔ (U j).normalCore
  have hc : ¬p ∣ C.normalCore.index := fun h => hn (h.trans
    (index_dvd_of_le (normal_le_normalCore.mpr (le_sup_right : (U j).normalCore ≤ C))))
  exact hi.not_ge ((mul_comm _ _).le.trans
    ((Nat.mul_le_mul_left p (W.proj_min (i := j) i)).trans (action_lower W.prime le_sup_left ha hc)))

end HerzogSchonheim.Exponents

