module

public import FEI.Slices
public import FEI.Trees

@[expose] public section


/-! The two data predicates in the shared-input construction. -/
noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a b : Cube}

def both := lit ⊗ₓ lit
def either := join lit lit
def one (a : Cube) : Fn a := fun _ => 1

theorem one_tree (a : Cube) : Tree (one a) := Tree.const a 1 (.inr rfl)
theorem one_avg (a : Cube) : avg (one a) = 1 := avg_const a 1

theorem hat_one (a : Cube) (s : a.X) : hat (one a) s = if s = a.nil then 1 else 0 := by
  simp [hat,one,avg_χ]

theorem pair_stats :
    avg either = 3/4 ∧ avg both = 1/4 ∧ I either = 1 ∧ I both = 1 := by
  have hh := literal.1
  have hl := Tree.leaf.boolean
  have he := (or_stats hl hl (by linarith) (by linarith)).2.1
  rw [both,either,he,avg_tensor,and_I hl hl,join,avg_neg,avg_tensor,avg_neg,hh,literal.2.1]
  norm_num

theorem both_hat (s : (bit ⊗ᶜ bit).X) : hat both s = 1/4 := by
  obtain ⟨s,t⟩ := s
  rw [both,hat_tensor]
  cases s <;> cases t <;> norm_num [hat,avg_bit,lit,χ]

theorem pair_law (s : (bit ⊗ᶜ bit).X) :
    upper (power either) s * (1/4) = |hat either s| * upper (power both) s ∧
    0 < upper (power both) s := by
  obtain ⟨s,t⟩ := s
  unfold upper
  rw [sum_pair, sum_pair]
  cases s <;> cases t <;>
    norm_num [sum_bit,sub,power,both,either,join,neg,tensor,
      hat,avg_pair,avg_bit,lit,χ]

theorem either_sums :
    (∑ s, |hat either s|) = 3/2 ∧ (∑ s, hat either s) = 1 := by
  rw [sum_pair,sum_pair]
  norm_num [sum_bit,either,join,neg,tensor,hat,avg_pair,avg_bit,lit,χ]

@[reducible] def data : ℕ → Cube
  | 0 => unit
  | m+1 => (bit ⊗ᶜ bit) ⊗ᶜ data m

def g : (m : ℕ) → Fn (data m)
  | 0 => one unit
  | m+1 => either ⊗ₓ g m

def h : (m : ℕ) → Fn (data m)
  | 0 => one unit
  | m+1 => both ⊗ₓ h m

def τ (m : ℕ) : ℝ := (1/4)^m

theorem data_n (m : ℕ) : (data m).n = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih => change 1 + 1 + (data m).n = _; omega

theorem data_tree (m : ℕ) : Tree (g m) ∧ Tree (h m) := by
  induction m with
  | zero => exact ⟨one_tree _,one_tree _⟩
  | succ m ih => exact ⟨(Tree.leaf.or Tree.leaf).and ih.1,(Tree.leaf.and Tree.leaf).and ih.2⟩

theorem data_absorb (m : ℕ) (x : (data m).X) : g m x * h m x = h m x := by
  induction m with
  | zero => simp [g,h,one]
  | succ m ih =>
    obtain ⟨⟨s,t⟩,x⟩ := x
    have H : either (s,t) * both (s,t) = both (s,t) := by
      cases s <;> cases t <;> norm_num [either,both,join,lit,neg,tensor]
    change either (s,t) * g m x * (both (s,t) * h m x) = _
    rw [mul_mul_mul_comm,H,ih]
    rfl

theorem data_avg (m : ℕ) : avg (g m) = (3/4)^m ∧ avg (h m) = τ m := by
  induction m with
  | zero => simp [g,h,one_avg,τ]
  | succ m ih =>
    rw [g,h,avg_tensor,avg_tensor,ih.1,ih.2,pair_stats.1,pair_stats.2.1]
    unfold τ
    constructor <;> rw [pow_succ,mul_comm]

theorem data_I (m : ℕ) :
    I (g (m+1)) = (3/4)^m + 3/4 * I (g m) ∧
    I (h (m+1)) = (1/4)^m + 1/4 * I (h m) := by
  have hg := (data_tree m).1.boolean
  have hh := (data_tree m).2.boolean
  rw [g,h,and_I (f := either) (Tree.leaf.or Tree.leaf).boolean hg,
    and_I (f := both) (Tree.leaf.and Tree.leaf).boolean hh,
    pair_stats.2.2.1,pair_stats.2.2.2,pair_stats.1,pair_stats.2.1,
    (data_avg m).1,(data_avg m).2,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem data_I_bound (m : ℕ) : I (g m) ≤ 2 ∧ I (h m) ≤ 1 := by
  have hg : I (g 0) = 0 := I_one _
  have hh : I (h 0) = 0 := I_one _
  induction m with
  | zero => rw [hg,hh]; norm_num
  | succ m ih =>
    rw [(data_I m).1,(data_I m).2]
    constructor
    · by_cases hm : m < 3
      · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl|rfl|rfl <;> norm_num [(data_I _).1,hg]
      have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num) (show 3 ≤ m by omega)
      linarith [ih.1]
    · by_cases hm : m = 0
      · rw [hm,hh]; norm_num
      have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num) (show 1 ≤ m by omega)
      linarith [ih.2]

theorem data_law (m : ℕ) (s : (data m).X) :
    hat (h m) s = τ m ∧
    upper (power (g m)) s * τ m = |hat (g m) s| * upper (power (h m)) s ∧
    0 < upper (power (h m)) s := by
  induction m with
  | zero =>
    cases s
    norm_num [g,h,one,τ,upper,power,hat,avg_unit,sum_unit,χ,sub]
  | succ m ih =>
    obtain ⟨s,t⟩ := s
    have ⟨h₁,h₂,h₃⟩ := ih t
    have ⟨h₄,h₅⟩ := pair_law s
    rw [g,h,hat_tensor,both_hat,h₁,power_tensor,power_tensor,upper_tensor,
      upper_tensor,hat_tensor,abs_mul,show τ (m+1) = 1/4 * τ m by unfold τ; rw [pow_succ,mul_comm]]
    refine ⟨rfl,?_,mul_pos h₅ h₃⟩
    rw [mul_mul_mul_comm,h₄,h₂,mul_mul_mul_comm]

theorem sum_hats (u : Fn a) (v : Fn b) :
    (∑ s, |hat (u ⊗ₓ v) s|) = (∑ s, |hat u s|) * (∑ t, |hat v t|) ∧
    (∑ s, hat (u ⊗ₓ v) s) = (∑ s, hat u s) * (∑ t, hat v t) := by
  rw [sum_pair,sum_pair]
  simp only [hat_tensor,abs_mul,← mul_sum,← sum_mul,and_self]

theorem data_sums (m : ℕ) :
    (∑ s, |hat (g m) s|) = (3/2)^m ∧ (∑ s, hat (g m) s) = 1 := by
  induction m with
  | zero => simp [g,hat_one,nil]
  | succ m ih =>
    rw [g,(sum_hats either (g m)).1,(sum_hats either (g m)).2,ih.1,ih.2,
      either_sums.1,either_sums.2,pow_succ,mul_comm,one_mul]
    exact ⟨rfl,rfl⟩

theorem good_mass (m : ℕ) (hm : 2 ≤ m) :
    (3/2:ℝ)^m / 4 ≤ ∑ s, if s = (data m).nil then 0 else
        (|hat (g m) s| + hat (g m) s)/2 := by
  let F : Fn (data m) := fun s => (|hat (g m) s| + hat (g m) s)/2
  have h₀ : F (data m).nil = (3/4)^m := by
    unfold F
    rw [hat_nil,(data_avg m).1,abs_of_nonneg (by positivity)]
    ring
  have H : (∑ s, if s = (data m).nil then 0 else F s) + F (data m).nil = ∑ s, F s := by
    have he : (∑ s, if s = (data m).nil then F s else 0) = F (data m).nil := by simp
    rw [← he, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    split <;> simp
  rw [h₀] at H
  have hs : ∑ s, F s = ((3/2:ℝ)^m + 1)/2 := by
    unfold F
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,(data_sums m).1,(data_sums m).2]
  rw [hs] at H
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
  have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (3/2:ℝ)^m by positivity)
  rw [← mul_pow,show (1/2:ℝ)*(3/2) = 3/4 by norm_num] at hh
  change _ ≤ ∑ s, if s = (data m).nil then 0 else F s
  linarith
end FEI
