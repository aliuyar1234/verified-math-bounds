module

public import HerzogSchonheim.WeightedStep
import Mathlib.Tactic.Positivity

/-! # Multiplying the subgroup weights in an extension -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {c : Box}
variable {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

def Scheme (c : Box) (m : ℕ) : Prop :=
  c ≠ [] ∧ ∀ d, d ∣ m → Fits c d ∧ wt c d = (d:ℚ)⁻¹

variable {N : Subgroup G} [N.Normal]

theorem discounted_mass (hc : Scheme c (Nat.card G)) {w : ι → ℚ}
    (hi : Set.InjOn (fun i => (H i).index) S) (hw : ∀ i ∈ S, 0 ≤ w i)
    (B : OnHeads c N S H g w) :
    (Nat.card G:ℚ) * (base c * ∑ i ∈ S, w i / (H i).index) ≤
      ∑ x : G, density c (S.filter (Touch H g N x)) (fun i => (H i).relIndex N) := by
  have hf (i : ι) := hc.2 _ (H i).index_dvd_card
  have h := weighted_step (fun i _ => (hf i).1) hw B (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [one_mul,reward_unit] at h
  exact le_trans (mul_le_mul_of_nonneg_left (reward_lower hi (fun i _ => (hf i).1)
    (fun i _ => (hf i).2) w) (Nat.cast_nonneg _)) h

theorem distinct_mass (hc : Scheme c (Nat.card G)) (hs : S.Nonempty)
    (hi : Set.InjOn (fun i => (H i).index) S) (B : OnHeads c N S H g (fun _ => 1)) :
    (Nat.card G:ℚ) * (base c * mass H S) <
      ∑ x : G, density c (S.filter (Touch H g N x)) (fun i => (H i).relIndex N) := by
  have hf (i : ι) := hc.2 _ (H i).index_dvd_card
  have h := weighted_step (fun i _ => (hf i).1) (fun _ _ => zero_le_one) B
    (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [one_mul,reward_unit] at h
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (strict_lower hc.1 hs hi
    (fun i _ => (hf i).1) (fun i _ => (hf i).2)) (Nat.cast_pos.mpr Nat.card_pos)) h

def Comparison (c : Box) (w : Subgroup G → ℚ) : Prop :=
  ∀ {I : Type v} (T : Finset I) (U : I → Subgroup G) (a : I → G),
    (Nat.card G:ℚ) * reward c T (fun i => (U i).index) (fun i => w (U i)) ≤
      ∑ x : G, flag (∃ i ∈ T, x ∈ a i • (U i : Set G))

def Upper (c : Box) (N : Subgroup G) (w : Subgroup G → ℚ) : Prop :=
  ∀ {I : Type v} (T : Finset I) (U : I → Subgroup G) (a : I → G),
    OnHeads c N T U a (fun i => w (U i ⊔ N))

variable [Fintype N]

theorem Comparison.extend {a : Subgroup N → ℚ} {b : Subgroup G → ℚ}
    (ha : ∀ U, 0 ≤ a U) (hb : ∀ U, 0 ≤ b U)
    (hc : Scheme c (Nat.card G)) (A : Comparison.{u,v} c a) (B : Upper.{u,v} c N b) :
    Comparison.{u,v} c (fun U => a (U.subgroupOf N) * b (U ⊔ N)) := by
  intro I T U g
  let L := fun i => (U i).subgroupOf N
  let D (x : G) := T.filter (Touch U g N x)
  let F (x : G) := flag (∃ i ∈ T, x ∈ g i • (U i : Set G))
  have h := weighted_step (fun i _ => (hc.2 _ (U i).index_dvd_card).1)
    (fun _ _ => hb _) (B T U g) (fun i => a (L i)) (fun _ _ => ha _)
  have he (x : G) : (Nat.card N:ℚ) * reward c (D x) (fun i => (U i).relIndex N) (fun i => a (L i))
      ≤ ∑ y : N, F (x * y.val) := by
    let r (i : I) := if h : Touch U g N x i then Classical.choose h else (1:N)
    apply le_trans (A (D x) L r)
    refine sum_le_sum fun y _ => flag_mono ?_
    rintro ⟨i,hi,hy⟩
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have hr : x * (r i).val ∈ g i • (U i : Set G) := by
      simpa only [r,dite_eq_left hx] using Classical.choose_spec hx
    exact ⟨i,hi,(slice_mem N x hr y).mp hy⟩
  have ht := sum_le_sum (s := univ) (fun x _ => he x)
  rw [← mul_sum,sum_comm] at ht
  have hu (y : N) : ∑ x : G, F (x * y.val) = ∑ x : G, F x :=
    Equiv.sum_comp (Equiv.mulRight y.val) F
  simp_rw [hu,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at ht
  exact h.trans (le_of_mul_le_mul_left ht (Nat.cast_pos.mpr Nat.card_pos))

end HerzogSchonheim.Exponents
