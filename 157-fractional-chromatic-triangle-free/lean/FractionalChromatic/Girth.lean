import Std

namespace GirthSeven

/-- Coefficients in ascending order, with the empty list denoting zero. -/
abbrev Polynomial := List Rat

def add : Polynomial → Polynomial → Polynomial
  | [], q => q
  | p, [] => p
  | x :: p, y :: q => (x + y) :: add p q

def mul : Polynomial → Polynomial → Polynomial
  | [], _ => []
  | x :: p, q => add (q.map (x * ·)) (0 :: mul p q)

def power (p : Polynomial) : Nat → Polynomial
  | 0 => [1]
  | k+1 => mul p (power p k)

def eval (x : Rat) : Polynomial → Rat
  | [] => 0
  | c :: p => c + x*eval x p

theorem eval_add (x : Rat) (p q : Polynomial) : eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add, eval, Rat.zero_add]
  | cons c p ih => cases q <;> simp [add, eval, ih] <;> grind only

theorem eval_mul (x : Rat) (p q : Polynomial) : eval x (mul p q) = eval x p * eval x q := by
  have scale (c : Rat) (r : Polynomial) : eval x (r.map (c * ·)) = c*eval x r := by
    induction r with
    | nil => simp [eval]
    | cons v r ih => simp only [List.map_cons, eval, ih]; grind only
  induction p with
  | nil => simp [mul, eval]
  | cons c p ih => simp only [mul, eval_add, scale, eval, ih]; grind only

theorem eval_power (x : Rat) (p : Polynomial) (k : Nat) :
    eval x (power p k) = (eval x p)^k := by
  induction k with
  | zero => simp [power, eval, Rat.add_zero, Rat.pow_zero]
  | succ k ih => simp only [power, eval_mul, ih, Rat.pow_succ]; grind only

private def divideCoeffs (k : Nat) : Polynomial → Polynomial
  | [] => []
  | c :: p => c / (k : Rat) :: divideCoeffs (k+1) p

private def multiplyCoeffs (k : Nat) : Polynomial → Polynomial
  | [] => []
  | c :: p => (c*(k : Rat)) :: multiplyCoeffs (k+1) p

/-- Antiderivative with zero constant term. -/
def primitive (p : Polynomial) : Polynomial := 0 :: divideCoeffs 1 p

def derivative (p : Polynomial) : Polynomial := multiplyCoeffs 1 p.tail

theorem derivative_primitive (p : Polynomial) : derivative (primitive p) = p := by
  suffices ∀ k : Nat, 0 < k → multiplyCoeffs k (divideCoeffs k p) = p by
    exact this 1 (by decide)
  induction p with
  | nil => intros; rfl
  | cons c p ih =>
    intro k hk
    have pos : (0 : Rat) < k := Rat.natCast_lt_natCast.mpr hk
    simp only [divideCoeffs, multiplyCoeffs, Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    rw [ih (k+1) (by omega)]

def step (p : Polynomial) : Polynomial :=
  add [1] ((primitive (power p 3)).map (- ·))

def q₁ : Polynomial := [1, -1]
def q₂ : Polynomial := step q₁
def q₃ : Polynomial := step q₂

/-- Evaluate the zero-constant primitive at one. -/
def integral01 (p : Polynomial) : Rat := (primitive p).sum

theorem integral_endpoints (p : Polynomial) :
    integral01 p = eval 1 (primitive p) - eval 0 (primitive p) := by
  have eval1 (q : Polynomial) : eval 1 q = q.sum := by
    induction q with
    | nil => rfl
    | cons c q ih => simp [eval, ih]
  rw [eval1]
  unfold integral01 primitive
  simp [eval]; grind only

theorem integral_q₃ : integral01 (power q₃ 4) =
    (50140097512491670794133 : Rat) / 162701549018239795200000 := by decide +kernel

theorem marginal_gt : (200 : Rat) / 649 < integral01 (power q₃ 4) := by
  rw [integral_q₃]
  decide +kernel

theorem reciprocal_lt : 1 / integral01 (power q₃ 4) < (649 : Rat)/200 := by
  rw [integral_q₃]
  decide +kernel

end GirthSeven
