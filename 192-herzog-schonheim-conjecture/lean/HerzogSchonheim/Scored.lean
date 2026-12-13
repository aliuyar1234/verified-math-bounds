module

public import HerzogSchonheim.BinaryProjection
public import HerzogSchonheim.Reduction2520
import Mathlib.Tactic.Positivity

/-! # The discounted comparison tracks the index inside a prescribed normal subgroup -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup Finset
open scoped Classical Pointwise
universe u v w
variable {G : Type u} [Group G] [Fintype G] {Q : Type w} [Group Q] [Fintype Q]
    {c : Box} {R A : Subgroup G} {n : ℕ}

def Scored (c : Box) (R : Subgroup G) : Prop :=
  ∃ j : Subgroup G → ℕ, (∀ D, 504 ^ j D ∣ D.relIndex R) ∧
    Comparison.{u,v} c (fun D => (2/3:ℚ) ^ j D)

theorem UnitBound.scored (hu : UnitBound.{u,v} c G) (R : Subgroup G) : Scored.{u,v} c R := by
  refine ⟨fun _ => 0,by simp,?_⟩
  intro I
  simp only [pow_zero]
  exact hu

theorem Scored.of_equiv (e : G ≃* Q) (h : Scored.{w,v} c (R.map e.toMonoidHom)) :
    Scored.{u,v} c R := by
  obtain ⟨j,hj,h⟩ := h
  refine ⟨fun D => j (D.map e.toMonoidHom),?_,?_⟩
  · intro D
    rw [← relIndex_map_map_of_injective (f := e.toMonoidHom) D R e.injective]
    exact hj _
  intro I T H g
  let V := fun i => (H i).map e.toMonoidHom
  let F (x : Q) := flag (∃ i ∈ T, x ∈ e (g i) • (V i : Set Q))
  have hs : ∑ x : G, flag (∃ i ∈ T, x ∈ g i • (H i : Set G)) = ∑ x : Q, F x := by
    rw [← Equiv.sum_comp e.toEquiv F]
    apply sum_congr rfl
    intro x _
    change _ = flag (∃ i ∈ T, e x ∈ e (g i) • (V i : Set Q))
    simp only [V,mem_leftCoset_iff,← map_inv,← map_mul,SetLike.mem_coe,Subgroup.mem_map_equiv,e.symm_apply_apply]
  have hh := h T V (fun i => e (g i))
  have he (i : I) : (V i).index = (H i).index := (H i).index_map_equiv e
  simp_rw [he] at hh
  rw [hs,Nat.card_congr e.toEquiv]
  exact hh

variable [R.Normal] [A.Normal] [Fintype A] [Fintype (G ⧸ A)]

omit [Fintype A] [Fintype (G ⧸ A)] in
theorem inner_split (ha : A ≤ R) (D : Subgroup G) :
    D.relIndex A * ((D ⊔ A).map (QuotientGroup.mk' A)).relIndex
        (R.map (QuotientGroup.mk' A)) = D.relIndex R := by
  rw [relIndex_map_map,QuotientGroup.ker_mk',sup_of_le_left (le_sup_right : A ≤ D ⊔ A),sup_of_le_left ha]
  apply mul_right_cancel₀ (show (D ⊔ R).index ≠ 0 from index_ne_zero_of_finite)
  rw [mul_assoc,normal_index_split D R]
  have he := normal_index_split (D ⊔ A) R
  rw [sup_assoc,sup_of_le_right ha] at he
  rw [he,normal_index_split]

set_option maxHeartbeats 1500000 in
theorem Scored.extend (hc : Scheme c (Nat.card G)) (ha : A ≤ R)
    (hA : Scored.{u,v} c (⊤ : Subgroup A))
    (hQ : Scored.{u,v} c (R.map (QuotientGroup.mk' A))) : Scored.{u,v} c R := by
  obtain ⟨a,ha',hA⟩ := hA
  obtain ⟨b,hb,hQ⟩ := hQ
  let F (D : Subgroup G) := (D ⊔ A).map (QuotientGroup.mk' A)
  refine ⟨fun D => a (D.subgroupOf A) + b (F D),?_,?_⟩
  · intro D
    have hh := ha' (D.subgroupOf A)
    rw [relIndex_top_right] at hh
    rw [pow_add,← inner_split ha]
    exact Nat.mul_dvd_mul hh (hb (F D))
  intro I
  simp only [pow_add]
  exact Comparison.series_step (N := A) (a := fun A => (2/3:ℚ) ^ a A) (b := fun D => (2/3:ℚ) ^ b D) (fun _ => by positivity) (fun _ => by positivity) hc hA hQ

theorem Alt7.scored (hn : 0 < n) (hp : 5040 ∣ n)
    (hi : ∀ z ∈ Alt7.incidence, Alt7.Enough z.1 z.2) :
    Scored.{0,v} (psi n) (⊤ : Subgroup Alt7) := by
  refine ⟨fun D => if D.index = 504 then 1 else 0,?_,?_⟩
  · intro D
    rw [relIndex_top_right]
    by_cases h : D.index = 504 <;> simp [h]
  have he (D : Subgroup Alt7) : (2/3:ℚ) ^ (if D.index = 504 then 1 else 0 : ℕ) = Alt7.fee D := by
    rw [Alt7.fee_index]
    split <;> simp
  intro I
  simp_rw [he]
  exact Alt7.of_incidence hn hp hi

end HerzogSchonheim.Exponents

