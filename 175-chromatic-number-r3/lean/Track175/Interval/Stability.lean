module

public import Track175.Derivative

@[expose] public section

/-! Perturbed spherical recurrence. Below the turning point a quadratic
energy controls error accumulation. Above it use the largest absolute
error and the terminal condition at degree 255. -/
noncomputable section
namespace Track175.Interval
open Bessel
set_option maxHeartbeats 850000

def drift : ℝ := 1/200000000000000
def tol : ℝ := 1/500000000000

def quad (l x u v : ℝ) := (u-l*v)^2+(x^2-l^2)*v^2

theorem quad_swap (l x y z : ℝ) :
    quad l x (x*y) z = quad l x (x*z) y := by unfold quad; ring

theorem quad_est {l x u v r : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hr : 0 ≤ r)
    (h : quad l x u v ≤ r^2) : |u-l*v| ≤ r := by
  have hh : 0 ≤ (x^2-l^2)*v^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  unfold quad at h
  nlinarith [sq_abs (u-l*v)]

theorem quad_step {l x u v w r : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hr : 0 ≤ r)
    (h : quad l x u v ≤ r^2) (he : |x*w+u-(2*l+1)*v| ≤ drift) :
    quad (l+1) x (x*v) w ≤ (r+drift)^2 := by
  have hf := quad_est hl hx hr h
  have hm := mul_le_mul he hf (abs_nonneg _) (by unfold drift; norm_num)
  rw [← abs_mul] at hm
  have hq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hq
  rw [quad_swap]
  unfold quad at h ⊢
  linarith [abs_le.mp hm, mul_nonneg hl (sq_nonneg v), sq_nonneg v]

structure Perturbation (x : ℝ) (n : ℕ) (f g : ℕ → ℝ) : Prop where
  range : 3/125 ≤ x
  size : 135 ≤ n
  first : |x*f 0| ≤ drift
  second : |g 0| ≤ drift
  shift : ∀ l, g (l+1) = x*f l
  step : ∀ l, l+1 < n → |x*f (l+1) + g l - (2*l+1)*f l| ≤ drift
  last : x < 135 → 256 ≤ n ∧ |f 255| ≤ tol

variable {x : ℝ} {n : ℕ} {f g : ℕ → ℝ}

theorem Perturbation.energy (h : Perturbation x n f g) (l : ℕ) (hn : l < n) (hl : l ≤ x) :
    quad l x (g l) (f l) ≤ (((l:ℝ)+2)*drift)^2 := by
  induction l with
  | zero =>
    have ha := pow_le_pow_left₀ (abs_nonneg _) h.first 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) h.second 2
    rw [sq_abs] at ha hb
    norm_num [quad]
    linarith [sq_nonneg drift]
  | succ l ih =>
    rw [Nat.cast_succ] at hl ⊢
    have hx : (l:ℝ) ≤ x := by linarith
    rw [h.shift,show ((l:ℝ)+1+2)*drift = (l+2)*drift+drift by ring]
    exact quad_step (by positivity) hx (by unfold drift; positivity)
      (ih (by omega) hx) (h.step _ hn)

theorem Perturbation.away (h : Perturbation x n f g) (l : ℕ) (hn : l < n)
    (hl : (l:ℝ)+1 ≤ x) : |f l| ≤ (l+2)*drift := by
  have hh := h.energy l hn (by linarith)
  have hc : 1 ≤ x^2-(l:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hr : 0 ≤ (l+2:ℝ)*drift := by unfold drift; positivity
  unfold quad at hh
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (f l)),sq_abs (f l),
    sq_nonneg (g l - (l:ℝ)*f l)]

theorem Perturbation.near (h : Perturbation x n f g) {l : ℕ} (hl : l ≤ 134)
    (hx : (l:ℝ) ≤ x) : |f l| ≤ tol := by
  have hn := h.size
  cases l with
  | zero =>
    have ht := h.first
    have hr := h.range
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x)] at ht
    unfold drift at ht
    unfold tol
    nlinarith [abs_nonneg (f 0)]
  | succ l =>
    have he := h.energy (l+1) (by omega) hx
    rw [h.shift,quad_swap] at he
    have hd := quad_est (by positivity) hx (by unfold drift; positivity) he
    rw [Nat.cast_succ] at hx hd
    have ht := h.away l (by omega) hx
    have hu := abs_add_le (x*f (l+1)-((l:ℝ)+1)*f l) (((l:ℝ)+1)*f l)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith : 0 ≤ x),
        abs_mul ((l:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+1)] at hu
    have hb : (l:ℝ) ≤ 133 := by exact_mod_cast (show l ≤ 133 by omega)
    have hc : (l:ℝ)+1 ≤ x := hx
    have ha : |f l| ≤ tol/2 := by unfold tol; unfold drift at ht; linarith
    have hg : ((l:ℝ)+1+2)*drift ≤ tol/2 := by unfold tol drift; linarith
    have hd' := mul_le_mul ha hc (by positivity) (by unfold tol; positivity)
    have hh : tol/2 ≤ x*(tol/2) := le_mul_of_one_le_left (by unfold tol; positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) l])
    apply le_of_mul_le_mul_left _ (by have := h.range; linarith : 0 < x)
    linarith

theorem Perturbation.bound (h : Perturbation x n f g) {l : ℕ} (hl : l ≤ 134) :
    |f l| ≤ tol := by
  by_cases hx : 135 ≤ x
  · exact h.near hl (by linarith [show (l:ℝ) ≤ 134 by exact_mod_cast hl])
  obtain ⟨hn,he⟩ := h.last (by linarith)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range 256) (fun j => |f j|)
    (by exact ⟨0,by simp⟩)
  apply (hm l (Finset.mem_range.mpr (by omega))).trans
  change |f i| ≤ tol
  have hi' := Finset.mem_range.mp hi
  by_cases hu : i = 255
  · exact hu.symm ▸ he
  by_cases hr : (i:ℝ) ≤ x
  · have hb : (i:ℝ) < 135 := by linarith
    have hi135 : i < 135 := by exact_mod_cast hb
    exact h.near (by omega) hr
  have hp := h.range
  have hne : i ≠ 0 := by intro hi0; simp [hi0] at hr; linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hs := h.step (j+1) (by omega)
  rw [h.shift] at hs
  have hm₁ := hm j (Finset.mem_range.mpr (by omega))
  have hm₂ := hm (j+1+1) (Finset.mem_range.mpr (by omega))
  have ht := abs_sub (x*f (j+1+1)+x*f j)
    (x*f (j+1+1)+x*f j-(2*((j+1:ℕ):ℝ)+1)*f (j+1))
  rw [sub_sub_cancel,abs_mul,abs_of_pos (by positivity : 0 < 2*((j+1:ℕ):ℝ)+1)] at ht
  have hh := abs_add_le (x*f (j+1+1)) (x*f j)
  rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < x)] at hh
  have hv := abs_nonneg (f (j+1))
  have hm' : 0 ≤ x := by linarith
  have hd : drift ≤ tol := by norm_num [tol,drift]
  linarith [mul_le_mul_of_nonneg_left hm₁ hm',mul_le_mul_of_nonneg_left hm₂ hm',
    mul_le_mul_of_nonneg_right (le_of_not_ge hr) hv]

end Track175.Interval
