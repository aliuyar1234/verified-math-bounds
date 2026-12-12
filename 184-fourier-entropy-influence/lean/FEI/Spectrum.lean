module

public import FEI.Cube
public import Mathlib.Tactic.LinearCombination

@[expose] public section


noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a b : Cube}

theorem hat_pair (F : Fn (a ⊗ᶜ b)) (s : a.X) (t : b.X) :
    hat F (s,t) = hat (a := a) (fun x => hat (a := b) (fun y => F (x,y)) t) s := by
  unfold hat
  rw [avg_pair]
  congr 1
  funext x
  rw [mul_comm, ← avg_mul]
  congr 1
  funext y
  simp only [χ]
  ring

theorem hat_bit (f : Fn bit) :
    hat f false = (f false + f true) / 2 ∧ hat f true = (f true - f false) / 2 := by
  simp only [hat, avg_bit, χ]
  constructor <;> norm_num; ring

theorem parseval (f : Fn a) : ∑ s, power f s = avg (c := a) (fun x => f x ^ 2) := by
  induction a with
  | unit => rw [sum_unit, avg_unit]; simp [power,hat,avg_unit,χ]
  | bit =>
    rw [sum_bit, avg_bit]
    simp only [power, (hat_bit f).1, (hat_bit f).2]
    ring
  | pair a b ha hb =>
    rw [sum_pair, sum_comm, avg_pair]
    simp only [power, hat_pair]
    unfold power at ha hb
    simp_rw [ha, ← hb]
    simp only [avg, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]

theorem mass {f : Fn a} (hf : Boolean f) : ∑ s, power f s = avg f := by
  rw [parseval]
  congr 1
  funext x
  rcases hf x with h|h <;> simp [h]

theorem mass_sign {f : Fn a} (hf : Boolean f) : ∑ s, power (sign f) s = 1 := by
  rw [parseval, ← avg_const a 1]
  congr 1
  funext x
  rcases hf x with h|h <;> norm_num [sign,h]

theorem power_nn (f : Fn a) (s : a.X) : 0 ≤ power f s := sq_nonneg _

theorem upper_nn {p : Fn a} (hp : ∀ s, 0 ≤ p s) (s : a.X) : 0 ≤ upper p s := by
  apply sum_nonneg
  intro t _
  split
  · exact hp t
  · exact le_rfl

theorem extra_nn {p : Fn a} (hp : ∀ s, 0 ≤ p s) (s : a.X) : 0 ≤ extra p s := by
  apply sum_nonneg
  intro t _
  split
  next h => exact mul_nonneg (sub_nonneg.mpr (sub_size a _ _ h)) (hp t)
  next => exact le_rfl

theorem upper_pos {p : Fn a} (hp : ∀ s, 0 ≤ p s) {s : a.X} (h : 0 < p s) :
    0 < upper p s := by
  apply lt_of_lt_of_le h
  have H := single_le_sum (f := fun t => if a.sub s t then p t else (0 : ℝ))
    (fun t (_ : t ∈ univ) => by split; exact hp t; exact le_rfl) (mem_univ s)
  rwa [ite_eq_left (sub_self a s)] at H

theorem upper_nil (p : Fn a) : upper p a.nil = ∑ t, p t := by simp [upper,sub_nil]
theorem extra_nil (p : Fn a) : extra p a.nil = deg p := by simp [extra,deg,sub_nil]

theorem upper_tensor (p : Fn a) (q : Fn b) (s : a.X) (t : b.X) :
    upper (p ⊗ₓ q) (s,t) = upper p s * upper q t := by
  unfold upper
  rw [sum_pair, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : a.sub s x <;> by_cases k : b.sub t y <;> simp [sub,tensor,h,k]

theorem extra_tensor (p : Fn a) (q : Fn b) (s : a.X) (t : b.X) :
    extra (p ⊗ₓ q) (s,t) = extra p s * upper q t + upper p s * extra q t := by
  unfold extra upper
  rw [sum_pair, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : a.sub s x <;> by_cases k : b.sub t y <;>
    simp [sub,tensor,size,h,k]; ring

theorem deg_tensor (p : Fn a) (q : Fn b) :
    deg (p ⊗ₓ q) = deg p * (∑ t, q t) + (∑ s, p s) * deg q := by
  rw [← extra_nil]
  simp only [nil, extra_tensor, extra_nil, upper_nil]

theorem endpoint_tensor {p : Fn a} {q : Fn b} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) :
    endpoint (p ⊗ₓ q) = endpoint p * (∑ t, q t) + (∑ s, p s) * endpoint q := by
  unfold endpoint
  rw [sum_pair, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [extra_tensor, upper_tensor]
  change p s * q t * _ = _
  rcases (hp s).eq_or_lt with h|h
  · simp [← h]
  rcases (hq t).eq_or_lt with k|k
  · simp [← k]
  have hs := upper_pos hp h
  have ht := upper_pos hq k
  field_simp

/-- Part of the endpoint expectation whose initial mask is nonempty. -/
def nonemptyM (p : Fn a) :=
  ∑ s, if s = a.nil then 0 else p s * (extra p s / upper p s)

theorem split_endpoint (p : Fn a) :
    endpoint p = nonemptyM p + p a.nil * (deg p / ∑ t, p t) := by
  rw [← extra_nil, ← upper_nil]
  let F : Fn a := fun s => p s * (extra p s / upper p s)
  have he : (∑ s, if s = a.nil then F s else 0) = F a.nil := by simp
  change _ = _ + F a.nil
  rw [← he, nonemptyM, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : s = a.nil <;> simp [h,F]

theorem deg_scale {p q : Fn a} (r : ℝ) (h : ∀ s, s ≠ a.nil → q s = r * p s) :
    deg q = r * deg p := by
  unfold deg
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil
  · simp [hs]
  rw [h _ hs]
  ring

theorem nonemptyM_scale {p q : Fn a} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ s, s ≠ a.nil → q s = r * p s) : nonemptyM q = r * nonemptyM p := by
  unfold nonemptyM
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil
  · simp [hs]
  have hu : upper q s = r * upper p s := by
    unfold upper
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    split
    next ht => rw [h t (sub_ne_nil ht hs)]
    next => rw [mul_zero]
  have he : extra q s = r * extra p s := by
    unfold extra
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    split
    next ht => rw [h t (sub_ne_nil ht hs)]; ring
    next => rw [mul_zero]
  rw [ite_eq_right hs, ite_eq_right hs, h s hs, hu, he, mul_div_mul_left _ _ hr, mul_assoc]

def plus (f : Fn a) := 4 * nonemptyM (power f)

theorem neg_power (f : Fn a) (s : a.X) (hs : s ≠ a.nil) :
    power (neg f) s = 1 * power f s := by
  have h : neg f = (fun x => (-1) * f x + 1) := by funext x; unfold neg; ring
  rw [h, power, hat_affine f _ _ hs, power]
  ring

theorem sign_power (f : Fn a) (s : a.X) (hs : s ≠ a.nil) :
    power (sign f) s = 4 * power f s := by
  unfold sign power
  simp only [sub_eq_add_neg, hat_affine f _ _ hs]
  ring

theorem I_eq (f : Fn a) : I f = 4 * deg (power f) := deg_scale _ (sign_power f)
theorem I_nn (f : Fn a) : 0 ≤ I f :=
  sum_nonneg fun s _ => mul_nonneg (size_nn a s) (power_nn _ _)
theorem plus_nn (f : Fn a) : 0 ≤ plus f := by
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro s _
  split
  · exact le_rfl
  · exact mul_nonneg (power_nn _ _)
      (div_nonneg (extra_nn (power_nn f) _) (upper_nn (power_nn f) _))

theorem M_eq {f : Fn a} (hf : Boolean f) :
    M f = plus f + (2 * avg f - 1)^2 * I f := by
  rw [M, split_endpoint, nonemptyM_scale (by norm_num : (4 : ℝ) ≠ 0) (sign_power f),
    mass_sign hf, div_one]
  have h : avg (sign f) = 2 * avg f - 1 := by unfold sign; rw [avg_sub, avg_mul, avg_const]
  simp only [power, hat_nil, h, I, plus]

theorem plus_le_M {f : Fn a} (hf : Boolean f) : plus f ≤ M f := by
  rw [M_eq hf]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (I_nn f))

theorem neg_stats (f : Fn a) : plus (neg f) = plus f ∧ I (neg f) = I f := by
  rw [plus, nonemptyM_scale one_ne_zero (neg_power f), one_mul, I_eq, deg_scale _ (neg_power f),
    one_mul, I_eq]
  exact ⟨rfl,rfl⟩

theorem and_I {f : Fn a} {g : Fn b} (hf : Boolean f) (hg : Boolean g) :
    I (f ⊗ₓ g) = avg g * I f + avg f * I g := by
  rw [I_eq, power_tensor, deg_tensor, mass hf, mass hg, I_eq, I_eq]
  ring

theorem endpoint_eq {f : Fn a} (hf : Boolean f) (_hp : 0 < avg f) :
    4 * endpoint (power f) = plus f + avg f * I f := by
  rw [split_endpoint, mass hf, plus, I_eq]
  have h : power f a.nil = avg f ^ 2 := by simp [power]
  rw [h]
  field_simp [_hp.ne']

theorem and_plus {f : Fn a} {g : Fn b} (hf : Boolean f) (hg : Boolean g)
    (hp : 0 < avg f) (hq : 0 < avg g) :
    plus (f ⊗ₓ g) = avg g * plus f + avg f * plus g +
      avg f * avg g * ((1 - avg g) * I f + (1 - avg f) * I g) := by
  have H := endpoint_eq (hf.tensor hg) (by rw [avg_tensor]; exact mul_pos hp hq)
  rw [power_tensor, endpoint_tensor (power_nn f) (power_nn g), mass hf, mass hg,
    avg_tensor, and_I hf hg] at H
  linear_combination -H + avg g * (endpoint_eq hf hp) + avg f * (endpoint_eq hg hq)

theorem literal : avg lit = 1/2 ∧ I lit = 1 ∧ plus lit = 0 := by
  rw [I_eq, plus, deg, nonemptyM, sum_bit, sum_bit, avg_bit]
  norm_num [power,hat,avg_bit,extra,sum_bit,χ,lit,sub,size,nil]
end FEI
