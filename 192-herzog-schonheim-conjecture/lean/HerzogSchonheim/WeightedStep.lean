module

public import HerzogSchonheim.WeightedMerge
public import HerzogSchonheim.Payoff
public import HerzogSchonheim.PrimeStep
import Mathlib.Tactic.Positivity

/-! # The discounted comparison and the fiber step of Lemma 95 -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {ι : Type v} {S : Finset ι} {c : Box} {h l d : ι → ℕ} {w : ι → ℚ}

theorem unit_flag (S : Finset ι) (p : ι → Prop) :
    pay S (fun _ => 1) p = flag (∃ i ∈ S, p i) := by
  rw [pay_unit]
  by_cases h : ∃ i ∈ S, p i <;> simp [flag,h]

noncomputable def reward (c : Box) (S : Finset ι) (d : ι → ℕ) (w : ι → ℚ) : ℚ :=
  avg c fun x => pay S w (fun i => Pass c (d i) x)

theorem reward_unit (c : Box) (S : Finset ι) (d : ι → ℕ) :
    reward c S d (fun _ => 1) = density c S d := by
  simp only [reward,density,unit_flag]

theorem reward_lower (hi : Set.InjOn d S) (hf : ∀ i ∈ S, Fits c (d i))
    (hw : ∀ i ∈ S, wt c (d i) = (d i:ℚ)⁻¹) (w : ι → ℚ) :
    base c * (∑ i ∈ S, w i / (d i:ℚ)) ≤ reward c S d w := by
  have he (x : Point) : (∑ i ∈ S, w i * flag (x = code c (d i))) ≤
      pay S w (fun i => Pass c (d i) x) := by
    by_cases h : ∃ i ∈ S, x = code c (d i)
    · obtain ⟨i,hi',rfl⟩ := h
      rw [sum_eq_single_of_mem i hi', flag_true _ rfl,mul_one]
      · exact le_pay hi' (code_pass _)
      intro j hj hji
      apply mul_eq_zero_of_right
      apply flag_false
      intro hx
      have hh := wt_congr hx
      rw [hw i hi',hw j hj,inv_inj,Nat.cast_inj] at hh
      exact hji (hi hj hi' hh.symm)
    push Not at h
    rw [sum_eq_zero (fun i hi => by rw [flag_false _ (h i hi),mul_zero])]
    exact pay_nn
  refine le_trans (b := avg c fun x => ∑ i ∈ S, w i * flag (x = code c (d i))) ?_ (avg_mono he)
  rw [avg_sum c S (fun i x => w i * flag (x = code c (d i))),mul_sum]
  refine le_of_eq (sum_congr rfl fun i h => ?_)
  rw [avg_scale,avg_atom (hf i h),hw i h,div_eq_mul_inv]
  ac_rfl

theorem reward_split (c : Box) (hs : ∀ i ∈ S, 0 < h i ∧ 0 < l i ∧ Fits c (h i*l i))
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    reward c S (fun i => h i*l i) w ≤
      avg c fun x => avg c fun y => pay S w (fun i => Pass c (h i) x ∧ Pass c (l i) y) := by
  have ht := transfer (pairTotal (expectation c) (expectation c)) (expectation c)
    (fun z i => Pass c (h i) z.1 ∧ Pass c (l i) z.2)
    (fun x i => Pass c (h i*l i) x) w (fun _ => 1) hw (by
      intro T hT
      simp only [unit_flag]
      exact split_product c (fun i hi => hs i (hT hi)))
  simp only [mul_one] at ht
  exact ht

theorem pay_filter (S : Finset ι) (w : ι → ℚ) (p q : ι → Prop) [DecidablePred p] :
    pay (S.filter p) w q = pay S w (fun i => p i ∧ q i) := by
  refine le_antisymm (pay_le pay_nn ?_) (pay_le pay_nn ?_)
  · intro i hi hq
    exact le_pay (mem_filter.mp hi).1 ⟨(mem_filter.mp hi).2,hq⟩
  intro i hi h
  exact le_pay (mem_filter.mpr ⟨hi,h.1⟩) h.2

noncomputable def scaled {X : Type*} (a : ℚ) (ha : 0 ≤ a) (A : Total X) : Total X where
  eval := fun f => a * A.eval f
  mono := fun h => mul_le_mul_of_nonneg_left (A.mono h) ha
  add := fun _ _ => by rw [A.add,mul_add]
  scale := fun _ _ => by rw [A.scale,mul_left_comm]

variable {G : Type u} [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
variable {H : ι → Subgroup G} {g : ι → G}

/-- A test of (86) in the projected cosets, counted using the same number
of representatives per quotient point. -/
def OnHeads (c : Box) (N : Subgroup G) (S : Finset ι) (H : ι → Subgroup G) (g : ι → G)
    (w : ι → ℚ) : Prop :=
  ∀ T ⊆ S, (Nat.card G:ℚ) * reward c T (fun i => (H i ⊔ N).index) w ≤
    ∑ x : G, pay T (fun _ => 1) (Touch H g N x)

theorem weighted_step (hs : ∀ i ∈ S, Fits c (H i).index)
    (hw : ∀ i ∈ S, 0 ≤ w i) (B : OnHeads c N S H g w) (t : ι → ℚ) (ht : ∀ i ∈ S, 0 ≤ t i) :
    (Nat.card G:ℚ) * reward c S (fun i => (H i).index) (fun i => t i*w i) ≤
      ∑ x : G, reward c (S.filter (Touch H g N x)) (fun i => (H i).relIndex N) t := by
  let l := fun i => (H i).relIndex N
  let h := fun i => (H i ⊔ N).index
  have he (i : ι) : l i * h i = (H i).index := normal_index_split _ _
  have hsplit := reward_split c (S := S) (h := l) (l := h) (w := fun i => t i*w i)
    (fun i hi => ⟨Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,by rw [he];exact hs i hi⟩)
    (fun i hi => mul_nonneg (ht i hi) (hw i hi))
  simp_rw [he] at hsplit
  refine le_trans (mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg _)) ?_
  have aux (z : Point) :
      (Nat.card G:ℚ) * (avg c fun y => pay S (fun i => t i*w i)
        (fun i => Pass c (l i) z ∧ Pass c (h i) y)) ≤
      ∑ x : G, pay (S.filter (Touch H g N x)) t (fun i => Pass c (l i) z) := by
    let T := S.filter fun i => Pass c (l i) z
    have hu := transfer (Exponents.count (X := G))
      (scaled (Nat.card G:ℚ) (Nat.cast_nonneg _) (expectation c)) (Touch H g N)
      (fun y i => Pass c (h i) y) t w (S := T)
      (fun i hi => ht i (mem_filter.mp hi).1) (fun U hu => B U (hu.trans (filter_subset _ _)))
    change (Nat.card G:ℚ) * (avg c fun y => pay T (fun i => t i*w i)
      (fun i => Pass c (h i) y)) ≤ ∑ x : G, pay T t (Touch H g N x) at hu
    simpa only [T,pay_filter,and_comm] using hu
  rw [← avg_scale]
  apply le_trans (avg_mono aux)
  rw [avg_sum c univ (fun x z => pay (S.filter (Touch H g N x)) t (fun i => Pass c (l i) z))]
  exact le_rfl

end HerzogSchonheim.Exponents
