import DiffBases.TrigEnclosures
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace DiffBases.KernelGrid

/-- Each column stores the real and imaginary parts on one shared integer grid. -/
structure Pair where
  x : ℤ
  y : ℤ
  deriving DecidableEq

def rotate (q : ℤ) (w z : Pair) : Pair :=
  ⟨(z.x*w.x-z.y*w.y)/q,(z.x*w.y+z.y*w.x)/q⟩

def row (q : ℤ) (w : Pair) : ℕ → Pair
  | 0 => ⟨q,0⟩
  | n+1 => rotate q w (row q w n)

noncomputable def point (q : ℤ) (z : Pair) : ℂ := ⟨(z.x:ℝ)/q,(z.y:ℝ)/q⟩
noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

private theorem round_error {q : ℤ} (hq : 0 < q) (a : ℤ) :
    |((a/q:ℤ):ℝ)/q-(a:ℝ)/(q:ℝ)^2| ≤ 1/(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have he := Int.emod_add_ediv_mul a q
  have he' : ((a%q:ℤ):ℝ)+((a/q:ℤ):ℝ)*q = a := by exact_mod_cast he
  have hh : (0:ℝ) ≤ ((a%q:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hq.ne'
  have hl : ((a%q:ℤ):ℝ) < q := by exact_mod_cast Int.emod_lt_of_pos a hq
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem rotation_rounding {q : ℤ} (hq : 0 < q) (w z : Pair) :
    ‖point q (rotate q w z) - point q z * point q w‖ ≤ 2/(q:ℝ) := by
  have hx := round_error hq (z.x*w.x-z.y*w.y)
  have hy := round_error hq (z.x*w.y+z.y*w.x)
  push_cast at hx hy
  have hr := Complex.norm_le_abs_re_add_abs_im (point q (rotate q w z) - point q z * point q w)
  apply hr.trans
  simp only [point,rotate,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have re : (z.x:ℝ)/q*(w.x/q)-(z.y:ℝ)/q*(w.y/q) = ((z.x:ℝ)*w.x-z.y*w.y)/(q:ℝ)^2 := by ring
  have im : (z.x:ℝ)/q*(w.y/q)+(z.y:ℝ)/q*(w.x/q) = ((z.x:ℝ)*w.y+z.y*w.x)/(q:ℝ)^2 := by ring
  rw [re,im]
  exact (add_le_add hx hy).trans_eq (by ring)

private theorem phase_add (t s : ℝ) : phase (t+s) = phase t * phase s := by
  simp [phase,add_mul,Complex.exp_add]

/-- Errors grow linearly because the exact step has norm one. -/
theorem row_error {q : ℤ} (hq : 0 < q) (w : Pair) (t : ℝ)
    (hw : ‖point q w-phase t‖ ≤ 4/(q:ℝ)) (n : ℕ) (hn : 12*(n:ℝ) ≤ q) :
    ‖point q (row q w n)-phase (n*t)‖ ≤ 12*n/(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  induction n with
  | zero =>
    simp [row,point,phase,hp.ne']
    exact sub_eq_zero.mpr rfl
  | succ n ih =>
    have H := ih (by push_cast at hn; linarith)
    let z := point q (row q w n)
    let p := phase (n*t)
    have hnorm (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hz : ‖z‖ ≤ 2 := by
      have hh := norm_le_insert' z p
      have hfrac : 12*(n:ℝ)/(q:ℝ) ≤ 1 := (div_le_one hp).mpr (by push_cast at hn; linarith)
      change ‖z-p‖ ≤ _ at H
      rw [show ‖p‖ = 1 from hnorm _] at hh
      linarith
    have e : z*point q w-p*phase t = z*(point q w-phase t)+(z-p)*phase t := by ring
    have hprod : ‖z*point q w-p*phase t‖ ≤ 8/(q:ℝ) + 12*n/(q:ℝ) := by
      rw [e]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,hnorm,mul_one]
      have hmul := mul_le_mul hz hw (norm_nonneg _) (by norm_num)
      change ‖z-p‖ ≤ _ at H
      exact (add_le_add hmul H).trans_eq (by ring)
    have hround := rotation_rounding hq w (row q w n)
    have hfinal := dist_triangle (point q (row q w (n+1))) (z*point q w) (p*phase t)
    simp only [dist_eq_norm] at hfinal
    rw [Nat.cast_succ,add_mul,one_mul,phase_add]
    change ‖point q (row q w (n+1)) - p*phase t‖ ≤ _
    change ‖point q (row q w (n+1))-z*point q w‖ ≤ _ at hround
    apply hfinal.trans ((add_le_add hround hprod).trans ?_)
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith

end DiffBases.KernelGrid
