import Polya.Spectral

open Matrix
namespace Polya

/-- A real orthonormal eigenbasis makes the even compressed symbols symmetric. -/
def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x

theorem shifted_matrix_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₂ B₄ : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadratic (1-(4:ℝ) • B₂+(4:ℝ) • B₄) x =
    shifted (quadratic 1 x) (quadratic B₂ x) (quadratic B₄ x) := by
  simp [quadratic,shifted,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul]

theorem low_matrix_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₂ B₄ K : Matrix ι ι ℝ) (h₂ : B₂.IsHermitian) (h₄ : B₄.PosSemidef)
    (hK : K.IsHermitian) (hcut : (1-K).PosSemidef)
    (hshift : K=1-(4:ℝ) • B₂+(4:ℝ) • B₄)
    (hCS : ∀ x, (quadratic B₂ x)^2 ≤ quadratic 1 x * quadratic B₄ x) :
    K.PosSemidef ∧ (1-K).PosSemidef ∧ (B₂-B₄).PosSemidef ∧ (1-B₂).PosSemidef := by
  have H (x : ι → ℝ) : 0 ≤ quadratic K x ∧ quadratic B₄ x ≤ quadratic B₂ x ∧
      quadratic B₂ x ≤ quadratic 1 x := by
    have hh : quadratic K x = shifted (quadratic 1 x) (quadratic B₂ x) (quadratic B₄ x) :=
      hshift ▸ shifted_matrix_form B₂ B₄ x
    have h₀ : 0 ≤ quadratic (1 : Matrix ι ι ℝ) x := by
      simp only [quadratic,Matrix.one_mulVec,dotProduct]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hq : 0 ≤ quadratic B₄ x := by simpa [quadratic] using h₄.dotProduct_mulVec_nonneg x
    have hc : quadratic K x ≤ quadratic 1 x := by
      have := hcut.dotProduct_mulVec_nonneg x
      simpa [quadratic, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using this
    obtain ⟨hk,_,hb,hu⟩ := buckling_low_forms h₀ hq (hCS x) (hh ▸ hc)
    exact ⟨hh ▸ hk,hb,hu⟩
  refine ⟨.of_dotProduct_mulVec_nonneg hK (fun x => ?_), hcut,
    .of_dotProduct_mulVec_nonneg (h₂.sub h₄.1) (fun x => ?_),
    .of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub h₂) (fun x => ?_)⟩
  · simpa [quadratic] using (H x).1
  · simpa [quadratic, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using (H x).2.1
  · simpa [quadratic, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using (H x).2.2

end Polya

