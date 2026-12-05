import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DiffBases.Poly

abbrev Coeffs := List ℤ

def add : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (a : ℤ) (p : Coeffs) := p.map (a*·)

def linearMul (a b : ℤ) (p : Coeffs) : Coeffs :=
  add (scale a p) (0::scale b p)

def power (a b : ℤ) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => linearMul a b (power a b n)

def eval (x : ℝ) : Coeffs → ℝ
  | [] => 0
  | a::p => a + x*eval x p

private theorem eval_add (x : ℝ) (p q : Coeffs) :
    eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [eval,add]
  | cons a p ih => cases q <;> simp [eval,add,ih]
                   ring

private theorem eval_scale (x : ℝ) (c : ℤ) (p : Coeffs) :
    eval x (scale c p) = c*eval x p := by
  induction p with
  | nil => simp [eval,scale]
  | cons a p ih => simp only [scale,List.map_cons,eval,Int.cast_mul]; unfold scale at ih; rw [ih]; ring

private theorem eval_linearMul (x : ℝ) (a b : ℤ) (p : Coeffs) :
    eval x (linearMul a b p) = (a+b*x)*eval x p := by
  rw [linearMul,eval_add,eval,eval_scale,eval_scale]; push_cast; ring

private theorem eval_power (x : ℝ) (a b : ℤ) (n : ℕ) :
    eval x (power a b n) = (a+b*x)^n := by
  induction n with
  | zero => simp [power,eval]
  | succ n ih => rw [power,eval_linearMul,ih,pow_succ]; ring

/-- Multiply by the denominator after putting x = (l+r*y)/(d+d*y).
The coefficients are scaled Bernstein coefficients. -/
def transform (l r d : ℤ) : Coeffs → Coeffs
  | [] => []
  | a::p => add (scale a (power d d (p.length+1))) (linearMul l r (transform l r d p))

private theorem eval_transform (l r d : ℤ) (x y : ℝ)
    (hxy : (l+r*y : ℝ) = x*(d+d*y)) (p : Coeffs) :
    eval y (transform l r d p) = (d+d*y : ℝ)^p.length * eval x p := by
  induction p with
  | nil => simp [transform,eval]
  | cons a p ih =>
    rw [transform,eval_add,eval_scale,eval_power,eval_linearMul,ih,hxy,List.length_cons,eval,pow_succ]
    ring

private theorem eval_nonneg (p : Coeffs) (hp : p.all (fun a ↦ decide (0 ≤ a)) = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eval x p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hx (ih hp.2))

def validCell (p : Coeffs) (l r d : ℤ) : Bool :=
  (transform l r d p).all (fun a ↦ decide (0 ≤ a)) &&
    decide (0 ≤ ((transform r l d p).headD 0))

private theorem eval_zero_eq_head (p : Coeffs) : eval 0 p = p.headD 0 := by
  cases p <;> simp [eval]

theorem cell_nonneg {p : Coeffs} {l r d : ℤ} (h : validCell p l r d = true)
    (hd : 0 < (d : ℝ)) {x : ℝ} (hl : (l : ℝ) ≤ d*x) (hr : d*x ≤ r) :
    0 ≤ eval x p := by
  simp only [validCell,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h1,h2⟩ := h
  by_cases he : d*x = r
  · have hb := eval_transform r l d x 0 (by linarith) p
    have hc : 0 ≤ ((transform r l d p).headD 0 : ℤ) := h2
    rw [eval_zero_eq_head] at hb
    have hpos : 0 < ((d : ℝ)+d*0)^p.length := by simpa using pow_pos hd p.length
    exact nonneg_of_mul_nonneg_right (hb ▸ (show (0 : ℝ) ≤ ((transform r l d p).headD 0 : ℤ) by exact_mod_cast hc)) hpos
  · let y : ℝ := (d*x-l)/(r-d*x)
    have hgap : 0 < (r : ℝ)-d*x := sub_pos.mpr (lt_of_le_of_ne hr he)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hgap.le
    have hh : (l+r*y : ℝ) = x*(d+d*y) := by dsimp [y]; field_simp; ring
    have hb := eval_nonneg _ h1 hy
    rw [eval_transform l r d x y hh p] at hb
    exact nonneg_of_mul_nonneg_right hb (pow_pos (by positivity) _)

def expand (p q : Coeffs) : Coeffs → Coeffs
  | [] => []
  | a::as => add (scale a p) (expand q (add (linearMul 0 2 q) (scale (-1) p)) as)

noncomputable def cosineSum (θ : ℝ) (n : ℕ) (as : Coeffs) : ℝ :=
  match as with
  | [] => 0
  | a::as => a * Real.cos (n*θ) + cosineSum θ (n+1) as

private theorem eval_expand (θ : ℝ) (as p q : Coeffs) (n : ℕ)
    (hp : eval (Real.cos θ) p = Real.cos (n*θ))
    (hq : eval (Real.cos θ) q = Real.cos ((n+1 : ℕ)*θ)) :
    eval (Real.cos θ) (expand p q as) = cosineSum θ n as := by
  induction as generalizing p q n with
  | nil => rfl
  | cons a as ih =>
    rw [expand,eval_add,eval_scale,hp,cosineSum]
    congr 1
    apply ih _ _ _ hq
    rw [eval_add,eval_linearMul,eval_scale,hp,hq]
    push_cast
    rw [show ((n : ℝ)+1+1)*θ = ((n:ℝ)+1)*θ + θ by ring, Real.cos_add]
    have hcos := Real.cos_sub (((n:ℝ)+1)*θ) θ
    rw [show ((n:ℝ)+1)*θ - θ = n*θ by ring] at hcos
    linarith

theorem cosineSum_eq (as : Coeffs) (θ : ℝ) :
    cosineSum θ 0 as = eval (Real.cos θ) (expand [1] [0,1] as) := by
  symm
  apply eval_expand <;> simp [eval]

end DiffBases.Poly
