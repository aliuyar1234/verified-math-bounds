import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic

namespace MinimumOverlap
namespace Certificate

open Matrix

def residual {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (w : ℤ) (i j : Fin n) : ℤ :=
  A i j - w * ∑ k, B i k * B j k

/-- Symmetry and row deficits of the exact integer residual. -/
def Rows {n : ℕ} (R : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, R i j = R j i) ∧ ∀ i, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i

instance {n : ℕ} (R : Fin n → Fin n → ℤ) : Decidable (Rows R) := by
  unfold Rows
  infer_instance

def toReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

theorem rows_posSemidef {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ) (h : Rows R) :
    (toReal R).PosSemidef := by
  have hs : (toReal R).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, toReal, h.1 j i]
  apply hs.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have he : Module.End.HasEigenvalue (toReal R).toLin' (hs.eigenvalues i) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hs.eigenvalues_mem_spectrum_real i
  obtain ⟨k,hk⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hr : ∑ j ∈ Finset.univ.erase k, ‖toReal R k j‖ ≤ toReal R k k := by
    simp only [toReal, Real.norm_eq_abs]
    exact_mod_cast h.2 k
  exact sub_nonneg.mp (by linarith [(abs_le.mp (hk.trans hr)).1] :
    hs.eigenvalues i - 0 ≥ 0)

/-- A proposed integer factor proves a real matrix positive semidefinite
when its exact residual passes the row tests. -/
theorem gram_certificate {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (w : ℤ)
    (hw : 0 ≤ w) (h : Rows (residual A B w)) : (toReal A).PosSemidef := by
  have hs := rows_posSemidef (residual A B w) h
  have hg := (posSemidef_self_mul_conjTranspose (toReal B)).smul
    (show (0 : ℝ) ≤ w by exact_mod_cast hw)
  convert hs.add hg using 1
  ext i j
  simp [toReal, residual, Matrix.mul_apply]

end Certificate
end MinimumOverlap
