import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing

namespace FugledeCyclic
open Matrix Finset
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem psd_kill {D X : Matrix ι ι ℂ} (hd : D.PosSemidef) (hx : Xᴴ * D * X = 0) :
    D * X = 0 := by
  ext i j
  have hh : star (fun a => X a j) ⬝ᵥ D *ᵥ (fun a => X a j) = 0 := by
    rw [Matrix.mul_assoc] at hx
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.zero_apply,
      dotProduct,Matrix.mulVec,Pi.star_apply] using congrFun (congrFun hx j) j
  exact congrFun (hd.dotProduct_mulVec_zero_iff.mp hh) i

omit [DecidableEq ι] in
theorem psd_le_congr {D S : Matrix ι ι ℂ} (h : D ≤ S)
    {κ : Type} [Fintype κ] (X : Matrix ι κ ℂ) : Xᴴ * D * X ≤ Xᴴ * S * X := by
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same X

theorem projection_le {S : Matrix ι ι ℂ} (hS : S.PosSemidef)
    {k : ℕ} (hk : k ≠ 0) (hs : S*S = (k : ℂ) • S) :
    S ≤ (k : ℂ) • (1 : Matrix ι ι ℂ) := by
  let R := (k : ℂ) • (1 : Matrix ι ι ℂ) - S
  have hh : Rᴴ = R := by simp [R,hS.isHermitian.eq]
  have hr : R * R = (k : ℂ) • R := by
    unfold R
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
       Matrix.mul_smul,Matrix.mul_one,hs,sub_self,sub_zero]
  have h := (posSemidef_conjTranspose_mul_self R).smul
    (show (0 : ℂ) ≤ (k : ℂ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [hh,hr,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hk)] at h
  exact Matrix.le_iff.mpr h

/-- Lemma 4, using the trace of the anticommutator instead of a spectral decomposition.
Apply it to one diagonal block at a time. -/
theorem local_matrix {τ : Type} [Fintype τ] [DecidableEq τ] (hτ : 2 < Fintype.card τ)
    (D : τ → Matrix ι ι ℂ) (k : ℂ)
    (hp : ∀ t, (D t).PosSemidef) (hs : (∑ t, D t) ≤ k • (1 : Matrix ι ι ℂ))
    (hstrict : ∀ t (Y : Matrix ι ι ℂ), D t * Y = k • Y → Y = 0)
    (hz : ∀ t s, k • D t - D t * D t = k • D s - D s * D s)
    (t s : τ) : D t = D s := by
  by_cases hts : t = s
  · rw [hts]
  have hex : ∃ r : τ, r ∉ ({t,s} : Finset τ) := by
    by_contra! h
    have h' := card_le_card (show (univ : Finset τ) ⊆ {t,s} from fun i _ => h i)
    rw [card_univ,card_pair hts] at h'
    omega
  obtain ⟨r,hr⟩ := hex
  let X := D t - D s
  let R := k • (1 : Matrix ι ι ℂ) - (D t + D s)
  have hl : D r ≤ R := by
    have hh := (sum_le_sum_of_subset_of_nonneg
      (show insert r ({t,s} : Finset τ) ⊆ univ from subset_univ _)
      (f := D) (fun i _ _ => (hp i).nonneg)).trans hs
    rw [sum_insert hr,sum_pair hts] at hh
    exact le_sub_iff_add_le.mpr hh
  have hn := (hp r).nonneg.trans hl
  have hx : Xᴴ = X := by rw [show X = _ from rfl,conjTranspose_sub,
    (hp t).isHermitian.eq,(hp s).isHermitian.eq]
  have hant : R*X + X*R = 0 := by
    unfold R X
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    simp only [smul_sub]
    let F := fun i => k • D i - D i * D i
    calc
      _ = (F t - F s) + (F t - F s) := by unfold F; abel
      _ = 0 := by unfold F; rw [hz t s,sub_self,add_zero]
  have ht : (Xᴴ * R * X).trace = 0 := by
    have hh := congrArg (fun M => (M*X).trace) hant
    simp only [Matrix.add_mul,Matrix.zero_mul,trace_add,trace_zero] at hh
    rw [trace_mul_cycle R X X] at hh
    rw [hx]
    exact (mul_eq_zero.mp (by rw [two_mul]; exact hh : 2*(X*R*X).trace = 0)).resolve_left
      (by norm_num)
  have hr0 := ((Matrix.nonneg_iff_posSemidef.mp hn).conjTranspose_mul_mul_same X).trace_eq_zero_iff.mp ht
  have hd0 := le_antisymm ((psd_le_congr hl X).trans_eq hr0)
    ((hp r).conjTranspose_mul_mul_same X).nonneg
  have hrx := psd_kill (hp r) hd0
  have hy (i : τ) : D i * X = 0 := by
    apply hstrict i
    have hh := congrArg (fun M => M * X) (hz i r)
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hrx,smul_zero,
      Matrix.mul_zero,sub_zero,sub_eq_zero] at hh
    exact hh.symm
  have hxx : Xᴴ * X = 0 := by
    rw [hx,show X*X = D t*X - D s*X from Matrix.sub_mul _ _ _,hy,hy,sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hxx)

end FugledeCyclic
