import Std

namespace FractionalChromatic.IntPolynomial

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | c :: p, x => c + x * eval p x

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def scale (a : Int) (p : Poly) : Poly := p.map (a * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

/-- Translate the argument using Horner's rule. -/
def shift (a : Int) : Poly → Poly
  | [] => []
  | c :: p => let q := shift a p; add (c :: q) (scale a q)

@[simp] theorem eval_add (p q : Poly) (x : Int) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih => cases q <;> simp [add, eval, ih] <;> grind

@[simp] theorem eval_scale (a : Int) (p : Poly) (x : Int) :
    eval (scale a p) x = a * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons c p ih => simp only [scale, List.map_cons, eval] at *; grind

@[simp] theorem eval_mul (p q : Poly) (x : Int) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih => simp [mul, eval, ih]; grind

@[simp] theorem eval_shift (a : Int) (p : Poly) (x : Int) :
    eval (shift a p) x = eval p (x+a) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [shift, eval, ih]; grind

def envelope (k : Nat) : Poly → Nat
  | [] => 0
  | c :: p => c.natAbs + k * envelope k p

theorem abs_eval_le (p : Poly) (z : Int) (k : Nat) (hz : z.natAbs ≤ k) :
    (eval p z).natAbs ≤ envelope k p := by
  induction p with
  | nil => simp [eval, envelope]
  | cons c p ih =>
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul hz ih) _

/-- Sufficient test for positivity throughout the centered integer interval. -/
def checkNonneg (k : Nat) : Poly → Bool
  | [] => true
  | c :: p => decide ((k * envelope k p : Nat) ≤ c)

theorem nonneg_of_check {k : Nat} {p : Poly} (h : checkNonneg k p = true)
    (z : Int) (hz : z.natAbs ≤ k) : 0 ≤ eval p z := by
  cases p with
  | nil => simp [eval]
  | cons c p =>
    have hb := Nat.mul_le_mul hz (abs_eval_le p z k hz)
    rw [← Int.natAbs_mul] at hb
    have hu := Int.le_natAbs (a := -(z * eval p z))
    rw [Int.natAbs_neg] at hu
    simp [checkNonneg] at h
    simp [eval]
    omega

end FractionalChromatic.IntPolynomial
