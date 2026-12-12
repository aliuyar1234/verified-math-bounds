module

public import Track175.Residual.Defect
public import Track175.LegendreInt

@[expose] public section

/-! Error analysis of the simultaneous three-term test. Each tested integer
residual has magnitude at most 2^40 before dividing by the denominator.
The energy norm therefore accumulates at most 2^40 per degree. -/
noncomputable section
namespace Track175.Words
open Legendre
set_option maxHeartbeats 1500000

variable {a b : ℤ} {y i : ℕ}

def err (a b : ℤ) (y : ℕ) (n : ℕ) : ℝ :=
  center y n - (S:ℝ) * P ((a:ℝ)/b) n

theorem interior_angle (hb : 0 < b) (ha : |a| < b) : |(a:ℝ)/b| < 1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [abs_div, abs_of_pos hp, div_lt_one hp]
  exact_mod_cast ha

theorem local_energy (hb : 0 < b) (ha : |a| < b) {z : ℝ} (hz : |(b:ℝ)*z| ≤ 2^40) :
    z^2 ≤ (1-((a:ℝ)/b)^2)*(2^40:ℝ)^2 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hm := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs, mul_pow] at hm
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have he := mul_le_mul_of_nonneg_right (denominator_int hb ha) (sq_nonneg ((2:ℝ)^40))
  linarith

theorem local_step (h : test a b y) (ha : |a| < b) (hb : 0 < b) (hu : b ≤ 4500000)
    (hi : i+2 < N) :
    |(b:ℝ)*((center y (i+2):ℝ) -
      Legendre.next ((a:ℝ)/b) i (center y i) (center y (i+1)))| ≤ 2^40 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hh : |(resid a b y i:ℝ)| ≤ 2^40 := by exact_mod_cast residual_small h ha.le hu hi
  have he : (resid a b y i:ℝ) = ((i:ℝ)+2) * ((b:ℝ)*((center y (i+2):ℝ) -
      Legendre.next ((a:ℝ)/b) i (center y i) (center y (i+1)))) := by
    unfold resid Legendre.next
    push_cast
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < (i:ℝ)+2)] at hh
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ (i:ℝ)+2)).trans hh

theorem sequence_energy (h : test a b y) (ha : |a| < b) (hb : 0 < b) (hu : b ≤ 4500000)
    (hi : i+1 < N) : energy ((a:ℝ)/b) (err a b y i) (err a b y (i+1)) ≤
      (((i:ℝ)+1)*2^40)^2 := by
  have hx := interior_angle hb ha
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  induction i with
  | zero =>
    have hh : |(b:ℝ)*center y 1 - a*(S:ℝ)| ≤ 2^40 := by exact_mod_cast initial_small h ha.le hu
    have hc : |(b:ℝ)*((center y 1:ℝ) - S*((a:ℝ)/b))| ≤ 2^40 := by
      rwa [show (b:ℝ)*((center y 1:ℝ) - S*((a:ℝ)/b)) =
        (b:ℝ)*center y 1 - a*(S:ℝ) by field_simp]
    simp only [energy, err, P, (test_parts h).2.1, mul_one, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, sub_zero, zero_add, Nat.cast_zero, one_mul]
    rw [div_le_iff₀ (denominator hx), mul_comm (((2:ℝ)^40) ^ 2)]
    exact local_energy hb ha hc
  | succ n ih =>
    have he := (contract hx n _ _).trans (ih (by omega))
    have hh := perturb hx (by positivity) (by positivity) he
      (local_energy hb ha (local_step h ha hb hu hi))
    have hid : Legendre.next ((a:ℝ)/b) n (err a b y n) (err a b y (n+1)) +
        ((center y (n+2):ℝ) - Legendre.next ((a:ℝ)/b) n (center y n) (center y (n+1))) =
        err a b y (n+2) := by
      unfold err
      rw [P]
      unfold Legendre.next
      ring
    rw [hid] at hh
    push_cast
    exact hh.trans_eq (by ring)

theorem sequence_bound (h : test a b y) (ha : |a| < b) (hb : 0 < b) (hu : b ≤ 4500000)
    (hi : i < N) :
    |(center y i:ℝ) - (S:ℝ)*P ((a:ℝ)/b) i| ≤ 2^54 := by
  have hx := interior_angle hb ha
  change |err a b y i| ≤ _
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  by_cases hi' : i+1 < N
  · have hh := (dominates hx _ _).trans (sequence_energy h ha hb hu hi')
    have hn : (i:ℝ)+1 ≤ 16384 := by exact_mod_cast (show i+1 ≤ 16384 from Nat.le_of_lt_succ hi')
    exact hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have he : i = 16384 := by unfold N at *; omega
    subst i
    rw [← show 16383+1 = (16384:ℕ) from rfl]
    have hh := sequence_energy h ha hb hu (show 16383+1 < N by decide)
    rw [swap hx] at hh
    exact ((dominates hx _ _).trans hh).trans (by norm_num)

end Track175.Words
