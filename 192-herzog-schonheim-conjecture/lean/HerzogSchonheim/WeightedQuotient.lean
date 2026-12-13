module

public import HerzogSchonheim.WeightedSeries
import Mathlib.Tactic.Positivity

/-! # Transporting a weighted comparison from the quotient -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {Q : Type*} [Group Q] [Fintype Q] {c : Box}

private theorem sum_surjective (f : G →* Q) (hf : Function.Surjective f) (F : Q → ℚ) :
    (Nat.card Q:ℚ) * (∑ x : G, F (f x)) = (Nat.card G:ℚ) * ∑ y : Q, F y := by
  have he (y : Q) : ∑ x : G, F (f x * y) = ∑ x : G, F (f x) := by
    obtain ⟨z,rfl⟩ := hf y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight z) (fun u => F (f u))
  have hg (x : G) : ∑ y : Q, F (f x * y) = ∑ y : Q, F y :=
    Equiv.sum_comp (Equiv.mulLeft (f x)) F
  have hu := sum_comm (s := (univ : Finset Q)) (t := (univ : Finset G))
    (f := fun y x => F (f x * y))
  simpa only [he,hg,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using hu

variable {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)]

theorem Comparison.upper {w : Subgroup (G ⧸ N) → ℚ} (B : Comparison.{u,v} c w) :
    Upper.{u,v} c N (fun U => w (U.map (QuotientGroup.mk' N))) := by
  intro I T H g S _
  let f := QuotientGroup.mk' N
  let U := fun i => H i ⊔ N
  let V := fun i => (U i).map f
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hk (i : I) : f.ker ≤ U i := by
    rw [show f.ker = N from QuotientGroup.ker_mk' N]
    exact le_sup_right
  have he (i : I) : (V i).index = (U i).index := (U i).index_map_eq hf (hk i)
  let F (y : G ⧸ N) := flag (∃ i ∈ S, y ∈ f (g i) • (V i : Set (G ⧸ N)))
  have ht (x : G) : pay S (fun _ => 1) (Touch H g N x) = F (f x) := by
    rw [unit_flag]
    unfold F
    apply congrArg flag
    apply propext
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [touch_iff,mem_leftCoset_iff,← map_inv,← map_mul]
    change (g i)⁻¹ * x ∈ U i ↔ (g i)⁻¹ * x ∈ (V i).comap f
    rw [show (V i).comap f = U i from Subgroup.comap_map_eq_self (hk i)]
  have hs := B S V (fun i => f (g i))
  simp_rw [he] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Nat.card_pos : (0:ℚ) < Nat.card (G ⧸ N))
  simp_rw [ht]
  rw [sum_surjective f hf F,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem Comparison.series_step [Fintype N]
    {a : Subgroup N → ℚ} {b : Subgroup (G ⧸ N) → ℚ}
    (ha : ∀ U, 0 ≤ a U) (hb : ∀ U, 0 ≤ b U)
    (hc : Scheme c (Nat.card G)) (A : Comparison.{u,v} c a) (B : Comparison.{u,v} c b) :
    Comparison.{u,v} c (fun U => a (U.subgroupOf N) * b ((U ⊔ N).map (QuotientGroup.mk' N))) :=
  Comparison.extend ha (fun _ => hb _) hc A (Comparison.upper B)

end HerzogSchonheim.Exponents
