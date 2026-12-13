module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # The commuting projectors for the distinct eigenvalues -/

public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {P Z : Matrix I I ℝ}

private theorem diagonal_slice (f : I → ℝ) (x : ℝ) :
    let E := diagonal fun i => if f i = x then (1:ℝ) else 0
    E * E = E ∧ E * diagonal f = x • E ∧
      ∀ Y : Matrix I I ℝ, diagonal f * Y = Y * diagonal f → E * Y = Y * E := by
  intro E
  refine ⟨?_,?_,?_⟩
  · unfold E
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · ext i j
    simp only [E,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
    by_cases h : i = j
    · subst j
      by_cases he : f i = x <;> simp [he]
    simp [h]
  intro Y h
  ext i j
  have he := congrFun (congrFun h i) j
  rw [diagonal_mul,mul_diagonal,mul_comm (Y i j)] at he
  rw [show E = _ from rfl,diagonal_mul,mul_diagonal]
  by_cases hy : Y i j = 0
  · simp [hy]
  have h' := mul_right_cancel₀ hy he
  rw [h',mul_comm]

theorem spectral {A : Matrix I I ℝ} (h : A.IsHermitian) :
    ∃ (S : Finset ℝ) (E : ℝ → Matrix I I ℝ), ∑ x ∈ S, E x = 1 ∧
      ∀ x ∈ S, A.charpoly.IsRoot x ∧ E x * E x = E x ∧ E x * A = x • E x ∧
        ∀ Y, A * Y = Y * A → E x * Y = Y * E x := by
  let f := h.eigenvalues
  let S := univ.image f
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) h.eigenvectorUnitary
  have ha : A = F (diagonal f) := by simpa [f,F] using h.spectral_theorem
  let B (x : ℝ) := diagonal fun i => if f i = x then (1:ℝ) else 0
  have hs : ∑ x ∈ S, B x = 1 := by
    ext i j
    rw [Matrix.sum_apply,Matrix.one_apply]
    simp only [B,diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [S]
    simp [hij]
  refine ⟨S,fun x => F (B x),by rw [← map_sum,hs,map_one],?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv,hw⟩ := diagonal_slice f (f i)
  refine ⟨(Matrix.mem_spectrum_iff_isRoot_charpoly).mp (h.eigenvalues_mem_spectrum_real i),
    by rw [← map_mul,show B (f i) * B (f i) = B (f i) from hu],?_,?_⟩
  · conv_lhs => rhs;rw [ha]
    rw [← map_mul,show B (f i) * diagonal f = f i • B (f i) from hv,map_smul]
  intro Y hY
  obtain ⟨C,rfl⟩ := F.surjective Y
  change A * F C = F C * A at hY
  change F (B (f i)) * F C = F C * F (B (f i))
  have ht : diagonal f * C = C * diagonal f := by
    apply F.injective
    rw [map_mul,map_mul]
    rw [ha] at hY
    exact hY
  rw [← map_mul,← map_mul,show B (f i) * C = C * B (f i) from hw _ ht]

theorem rational_root (T : Matrix I I ℤ) {x : ℝ}
    (h : (T.map (algebraMap ℤ ℝ)).charpoly.IsRoot x)
    {d t : ℤ} (hd : d ≠ 0) (ht : x*d = t) : ∃ k : ℤ, x = k := by
  let r : ℚ := (t:ℚ)/d
  have he : algebraMap ℚ ℝ r = x := by
    simp only [r,map_div₀,map_intCast]
    exact (div_eq_iff (by exact_mod_cast hd : (d:ℝ) ≠ 0)).mpr ht.symm
  have hc : Polynomial.aeval r T.charpoly = 0 := by
    apply (algebraMap ℚ ℝ).injective
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,he,map_zero]
    rw [Matrix.charpoly_map,Polynomial.IsRoot.def,Polynomial.eval_map] at h
    rw [← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
    exact h
  obtain ⟨k,hk,_⟩ := exists_integer_of_is_root_of_monic T.charpoly_monic hc
  exact ⟨k,by rw [← he,hk];simp⟩

end HerzogSchonheim.Involution
