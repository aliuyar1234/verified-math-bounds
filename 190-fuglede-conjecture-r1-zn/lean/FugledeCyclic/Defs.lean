import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Squarefree

/-! Definitions for the finite cyclic Fuglede problem. The same integer labels are
used on the space and frequency sides. All digit positions start at the units digit. -/

noncomputable section
namespace FugledeCyclic

def charPair (N : ℕ) (x y : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x * y).val : ℂ) / (N : ℂ))

def IsSpectralPair (N : ℕ) [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ A.card = B.card ∧
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∑ a ∈ A, charPair N a (b₁ - b₂) = 0

def IsSpectral (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Prop :=
  ∃ B, IsSpectralPair N A B

def TilesWith (N : ℕ) (A D : Finset (ZMod N)) : Prop :=
  A.Nonempty ∧ D.Nonempty ∧
  ∀ g : ZMod N, ∃! z : ZMod N × ZMod N, z.1 ∈ A ∧ z.2 ∈ D ∧ z.1 + z.2 = g

def Tiles (N : ℕ) (A : Finset (ZMod N)) : Prop := ∃ D, TilesWith N A D

open scoped Classical in
def pureZeroLevels (N p n : ℕ) (B : Finset (ZMod N)) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j => ∑ b ∈ B, charPair N b (↑(N / p ^ j)) = 0

/-- Natural representatives of (1). Membership in J fixes the corresponding digit to 0. -/
def digitSet (p n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (p ^ n)).filter fun z =>
    ∀ j ∈ J, z / p ^ (n - j) % p = 0

/-- The factor C_t is unrestricted, so the two tests are exactly the preimage
of C_J × {0} under the reduction to C_(p^n) × C_s. -/
def commonComplementB (p n s t : ℕ) [NeZero (p ^ n * s * t)]
    (B : Finset (ZMod (p ^ n * s * t))) : Finset (ZMod (p ^ n * s * t)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * s * t) p n B) ∧ s ∣ z.val

def commonComplementA (p n m : ℕ) [NeZero (p ^ n * m)]
    (B : Finset (ZMod (p ^ n * m))) : Finset (ZMod (p ^ n * m)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * m) p n B) ∧
    Nat.gcd B.card m ∣ z.val

/-- Equation (14) with both digit factors read from the original spectrum. -/
def commonComplementC (p n q a m : ℕ) [NeZero (p ^ n * q ^ a * m)]
    (B : Finset (ZMod (p ^ n * q ^ a * m))) : Finset (ZMod (p ^ n * q ^ a * m)) :=
  Finset.univ.filter fun z =>
    z.val % p ^ n ∈ digitSet p n (pureZeroLevels (p ^ n * q ^ a * m) p n B) ∧
    z.val % q ^ a ∈ digitSet q a (pureZeroLevels (p ^ n * q ^ a * m) q a B) ∧
    Nat.gcd B.card m ∣ z.val

end FugledeCyclic
