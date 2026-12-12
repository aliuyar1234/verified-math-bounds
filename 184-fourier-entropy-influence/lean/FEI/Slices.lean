module

public import FEI.Spectrum

@[expose] public section

noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a : Cube}

/-- The second branch is selected by a true bit. -/
def mux (f g : Fn a) : Fn (bit ⊗ᶜ a) := fun (z,x) => if z = true then g x else f x

theorem avg_mux (f g : Fn a) : avg (mux f g) = (avg f + avg g)/2 := by
  rw [avg_pair, avg_bit]
  simp [mux]

theorem hat_mux (f g : Fn a) (s : a.X) :
    hat (mux f g) (false,s) = (hat f s + hat g s)/2 ∧
    hat (mux f g) (true,s) = (hat g s - hat f s)/2 := by
  rw [hat_pair, hat_pair, (hat_bit _).1, (hat_bit _).2]
  simp [mux]

theorem power_mux (f g : Fn a) (s : a.X) :
    power (mux f g) (false,s) + power (mux f g) (true,s) =
    (power f s + power g s)/2 := by
  simp only [power, (hat_mux f g s).1, (hat_mux f g s).2]
  ring

theorem I_mux (f g : Fn a) :
    I (mux f g) = (I f + I g)/2 + avg (c := a) (fun x => (g x - f x)^2) := by
  rw [I_eq, I_eq, I_eq, ← parseval (a := a) (fun x => g x - f x)]
  unfold deg
  rw [sum_pair, sum_bit, ← sum_add_distrib, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have hx : hat (a := a) (fun x => g x - f x) s = hat g s - hat f s := by
    simp only [hat, sub_mul, avg_sub]
  simp only [power, (hat_mux f g s).1, (hat_mux f g s).2, hx, size]
  norm_num
  ring

theorem I_mux_bound {f g : Fn a} (hf : Boolean f) (hg : Boolean g) :
    I (mux f g) ≤ (I f + I g)/2 + 1 := by
  rw [I_mux]
  apply add_le_add le_rfl
  rw [← avg_const a 1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  rcases hf x with h|h <;> rcases hg x with k|k <;> norm_num [h,k]

theorem upper_mux (f g : Fn a) (s : a.X) :
    upper (power (mux f g)) (false,s) =
      (upper (power f) s + upper (power g) s)/2 := by
  unfold upper
  rw [sum_pair, sum_bit, ← sum_add_distrib, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : a.sub s t
  · simpa [sub,h,div_eq_mul_inv] using power_mux f g t
  · simp [sub,h]

theorem extra_mux (f g : Fn a) (s : a.X) :
    extra (power f) s / 2 ≤ extra (power (mux f g)) (false,s) := by
  unfold extra
  rw [sum_pair, sum_bit, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro t _
  by_cases h : a.sub s t
  · simp [sub,h,size]
    have hn := mul_nonneg (sub_nonneg.mpr (sub_size a _ _ h)) (power_nn g t)
    have ht := power_nn (mux f g) (true,t)
    have he := congrArg (fun r : ℝ => (a.size t - a.size s) * r) (power_mux f g t)
    linarith
  · simp [sub,h]

theorem I_one (a : Cube) : I (a := a) (fun _ => 1) = 0 := by
  rw [I_eq]
  have H : deg (power (a := a) (fun _ => 1)) = 0 := by
    apply sum_eq_zero
    intro s _
    by_cases h : s = a.nil
    · simp [h]
    · simp [power, hat, avg_χ, h]
  rw [H, mul_zero]

theorem I_zero (a : Cube) : I (a := a) (fun _ => 0) = 0 := by
  rw [I_eq]
  simp [deg,power,hat,avg]
end FEI
