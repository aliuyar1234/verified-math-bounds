import Polya.Spectral
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Matrix ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

namespace Polya

/-- All four blocks written with the derivative operators moved onto the
wave or the second border column. -/
noncomputable def derivativeBlock {E F W T J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (waves : W → E) (A : T → F →L[ℂ] E) (c : J → F) :
    Matrix (W ⊕ (T × J)) (W ⊕ (T × J)) ℂ := Matrix.of fun i j =>
  match i, j with
  | .inl a, .inl b => inner ℂ (waves a) (waves b)
  | .inl a, .inr (t,b) => inner ℂ ((A t).adjoint (waves a)) (c b)
  | .inr (t,a), .inl b => inner ℂ (c a) ((A t).adjoint (waves b))
  | .inr (t,a), .inr (u,b) => inner ℂ (c a) ((A t).adjoint (A u (c b)))

theorem derivative_block_positive {E F W T J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Finite W] [Finite J] [Finite T]
    (waves : W → E) (A : T → F →L[ℂ] E) (c : J → F) :
    (derivativeBlock waves A c).PosSemidef := by
  convert joint_derivatives waves (fun t j => A t (c j)) using 1
  ext i j
  rcases i with a|⟨t,a⟩ <;> rcases j with b|⟨u,b⟩ <;>
    simp [derivativeBlock, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]

/-- The exterior block is the exact Gram defect under orthogonal projection. -/
theorem exterior_gram {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Finite J] (S : Submodule ℂ E) [S.HasOrthogonalProjection] (w : J → E) :
    (Matrix.gram ℂ w - Matrix.gram ℂ (fun j => S.starProjection (w j))).PosSemidef := by
  convert Matrix.posSemidef_gram ℂ (fun j => w j - S.starProjection (w j)) using 1
  ext i j
  have h₁ := (S.mem_orthogonal' _).mp (S.sub_starProjection_mem_orthogonal (w i))
    (S.starProjection (w j)) (S.starProjection_apply_mem _)
  have h₂ := (S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal (w j))
    (S.starProjection (w i)) (S.starProjection_apply_mem _)
  rw [inner_sub_left, sub_eq_zero] at h₁
  rw [inner_sub_right, sub_eq_zero] at h₂
  simp only [Matrix.sub_apply, Matrix.gram_apply, inner_sub_left, inner_sub_right, h₁, h₂]
  abel

/-- Pulling the square of the multiplier minus one back to the columns gives
exactly V + E - 2 G¹. -/
theorem energy_tangent {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : D.IsHermitian) (C : Matrix ι J ℂ) :
    (C.conjTranspose * C + C.conjTranspose * (D*D) * C -
      (C.conjTranspose*D*C+C.conjTranspose*D*C)).PosSemidef := by
  have H := Matrix.posSemidef_conjTranspose_mul_self ((D-1)*C)
  convert H using 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hD.eq, Matrix.conjTranspose_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

theorem buckling_cutoff_gram {ι J : Type*} [Fintype ι] [Fintype J]
    (B₂ B₄ : Matrix ι ι ℂ) (h : (B₂-B₄).PosSemidef) (C : Matrix ι J ℂ) :
    (C.conjTranspose*B₂*C-C.conjTranspose*B₄*C).PosSemidef := by
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using weighted_gram h C

end Polya

