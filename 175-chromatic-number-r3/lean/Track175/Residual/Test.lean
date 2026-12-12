module

public import Track175.Residual.Index

@[expose] public section

namespace Track175.Words

def S : ℤ := 2^104
def center (y : ℕ) (i : ℕ) : ℤ := digit y i - S
def poly (y : ℕ) := signed y S
def deriv (y : ℕ) := indexed y S

/-- All three-term residuals at once. A one-place shift moves a
coefficient to the next degree. This includes the initial equation bP₁=a. -/
def defect (a b : ℤ) (y : ℕ) : ℤ :=
  b * deriv y + B * (B * (b * (deriv y + poly y))) -
    B * (a * (2 * deriv y + poly y))

def test (a b : ℤ) (y : ℕ) : Bool :=
  fits y (2^106-1) && center y 0 == S && within (defect a b y) (2^40)

end Track175.Words
