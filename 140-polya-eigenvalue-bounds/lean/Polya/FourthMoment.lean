import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya
open MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem adjoint_contraction (A : E →L[ℝ] F) (hA : ∀ w, ‖A w‖ ≤ ‖w‖) (x : F) :
    ‖A.adjoint x‖ ≤ ‖x‖ := by
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound (by norm_num) (fun w => by simpa using hA w)
  have he : ‖A.adjoint‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
  calc
    ‖A.adjoint x‖ ≤ ‖A.adjoint‖*‖x‖ := A.adjoint.le_opNorm x
    _ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right (he ▸ ha) (norm_nonneg _)
    _ = _ := one_mul _

/-- A is the stacked column of momenta and T sends w to the column θw.
Self-adjointness of directional momentum is the intertwining identity. -/
theorem fourth_current_local (A : E →L[ℝ] F) (T : E →ₗᵢ[ℝ] F)
    (hA : ∀ w, ‖A w‖ ≤ ‖w‖)
    (hs : ∀ w, A.adjoint (T w) = T.toContinuousLinearMap.adjoint (A w))
    (w : E) (hw : ‖w‖ = 1) :
    let a := T.toContinuousLinearMap.adjoint (A w)
    let B := A.adjoint (A w)
    let p := inner ℝ w a
    let v := ‖A w‖^2
    |inner ℝ B a-p^3| ≤ 3*(v-p^2) ∧
      0 ≤ ‖B‖^2-p^4 ∧ ‖B‖^2-p^4 ≤ 6*(v-p^2) := by
  dsimp only
  let a := T.toContinuousLinearMap.adjoint (A w)
  let B := A.adjoint (A w)
  let p := inner ℝ w a
  let u := A w-p • T w
  let s := a-p • w
  let t := B-p^2 • w
  change |inner ℝ B a-p^3| ≤ _ ∧ _
  have tp : inner ℝ (T w) (A w) = p := (T.toContinuousLinearMap.adjoint_inner_right _ _).symm
  have Tnorm := T.norm_map w
  have hu : ‖u‖^2 = ‖A w‖^2-p^2 := by
    unfold u
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (T w) (A w),tp,norm_smul,
      Real.norm_eq_abs,Tnorm,hw,mul_one,sq_abs]
    ring
  have TT : T.toContinuousLinearMap.adjoint (T w) = w := by
    apply ext_inner_left ℝ
    intro z
    rw [T.toContinuousLinearMap.adjoint_inner_right]
    exact T.inner_map_map z w
  have htu : T.toContinuousLinearMap.adjoint u = s := by simp [u,s,a,TT]
  have hsu : ‖s‖ ≤ ‖u‖ := htu ▸ adjoint_contraction T.toContinuousLinearMap (fun x => (T.norm_map x).le) u
  have hTa : t = A.adjoint u + p • s := by
    simp only [u,s,t,B,map_sub,map_smul,hs, smul_sub, smul_smul, sq]
    abel
  have ha : ‖a‖ ≤ 1 := (adjoint_contraction T.toContinuousLinearMap (fun x => (T.norm_map x).le) _).trans ((hA w).trans hw.le)
  have hp : |p| ≤ 1 := (abs_real_inner_le_norm w a).trans (by simpa [hw] using ha)
  have ht : ‖t‖ ≤ 2*‖u‖ := by
    rw [hTa]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    linarith [adjoint_contraction A hA u, mul_le_mul hp hsu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  have wB : inner ℝ w B = ‖A w‖^2 := by
    simp [B, A.adjoint_inner_right]
  have ws : inner ℝ w s = 0 := by simp [s,p,inner_sub_right,real_inner_smul_right,hw]
  have wt : inner ℝ w t = ‖u‖^2 := by simp [t,wB,inner_sub_right,real_inner_smul_right,hw,hu]
  have hcross : |inner ℝ t s| ≤ 2*‖u‖^2 :=
    (abs_real_inner_le_norm t s).trans (by nlinarith [mul_le_mul ht hsu (norm_nonneg _) (by positivity : 0 ≤ 2*‖u‖)])
  have hB : B = t + p^2 • w := by simp [t]
  have has : a = s + p • w := by simp [s]
  have hcur : inner ℝ B a-p^3 = inner ℝ t s + p*‖u‖^2 := by
    rw [hB,has]; simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm w t,wt,ws,real_inner_self_eq_norm_sq,hw]; ring
  have hb2 : ‖B‖^2-p^4 = ‖t‖^2 + 2*p^2*‖u‖^2 := by
    rw [hB,norm_add_sq_real,real_inner_smul_right,real_inner_comm w t,wt,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p),hw]; ring
  rw [hcur,hb2,← hu]
  refine ⟨(abs_add_le ..).trans ?_, by positivity, ?_⟩
  · rw [abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖u‖)]
  · have hp2 : p^2 ≤ 1 := by nlinarith [sq_abs p, mul_self_le_mul_self (abs_nonneg p) hp]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) ht,
      mul_le_mul_of_nonneg_right hp2 (sq_nonneg ‖u‖)]

section Integration
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Cauchy–Schwarz for three scalar moments, directly from nonnegativity
of the integral of each translated square. -/
theorem first_moment_le_sqrt (r σ : X → ℝ) (hs : ∀ x, 0 ≤ σ x)
    (h0 : Integrable σ ν) (h1 : Integrable (fun x => r x*σ x) ν)
    (h2 : Integrable (fun x => (r x)^2*σ x) ν) :
    (∫ x, r x*σ x ∂ν) ≤ Real.sqrt ((∫ x, σ x ∂ν)*(∫ x, (r x)^2*σ x ∂ν)) := by
  apply Real.le_sqrt_of_sq_le
  have pq (z : ℝ) : 0 ≤ (∫ x, σ x ∂ν)*(z*z) +
      (-2*(∫ x, r x*σ x ∂ν))*z + ∫ x, (r x)^2*σ x ∂ν := by
    have hh := integral_nonneg (μ := ν) (f := fun x => (z*z)*σ x +
        (-2*z)*(r x*σ x) + (r x)^2*σ x) (fun x => by
          change 0 ≤ _ + _ + _
          nlinarith [mul_nonneg (sq_nonneg (z-r x)) (hs x)])
    erw [integral_add ((h0.const_mul (z*z)).add (h1.const_mul (-2*z))) h2,
      integral_add (h0.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul] at hh
    linarith
  have hh := discrim_le_zero pq
  unfold discrim at hh
  linarith

/-- Take ν to be the Fourier occupation measure f dμ. The equality is
the signed Plancherel link for the fourth current. -/
theorem signed_fourth_moment (r p σ d b2 : X → ℝ) (hr : ∀ x, 0 ≤ r x) (hs : ∀ x, 0 ≤ σ x)
    (hc : ∀ x, |d x-(p x)^3| ≤ 3*σ x)
    (hb : ∀ x, |b2 x-(p x)^4| ≤ 6*σ x)
    (h0 : Integrable σ ν) (h1 : Integrable (fun x => r x*σ x) ν)
    (h2 : Integrable (fun x => (r x)^2*σ x) ν)
    (hc3 : Integrable (fun x => r x*(p x)^3) ν) (hc4 : Integrable (fun x => (p x)^4) ν)
    (hd : Integrable (fun x => r x*d x) ν) (hB : Integrable b2 ν)
    (link : (∫ x, r x*d x ∂ν) = ∫ x, b2 x ∂ν) :
    |∫ x, r x*(p x)^3-(p x)^4 ∂ν| ≤
      3*Real.sqrt ((∫ x, σ x ∂ν)*(∫ x, (r x)^2*σ x ∂ν)) + 6*(∫ x, σ x ∂ν) := by
  let G := fun x => (r x*(p x)^3-r x*d x) + (b2 x-(p x)^4)
  have gid : (∫ x, r x*(p x)^3-(p x)^4 ∂ν) = ∫ x, G x ∂ν := by
    unfold G
    erw [integral_sub hc3 hc4, integral_add (hc3.sub hd) (hB.sub hc4),
      integral_sub hc3 hd, integral_sub hB hc4,link]
    ring
  have point (x) : |G x| ≤ 3*(r x*σ x) + 6*σ x := by
    apply (abs_add_le ..).trans
    rw [← mul_sub, abs_mul,abs_of_nonneg (hr x),abs_sub_comm ((p x)^3)]
    linarith [mul_le_mul_of_nonneg_left (hc x) (hr x),hb x]
  rw [gid]
  apply (abs_integral_le_integral_abs).trans
  apply (integral_mono (((hc3.sub hd).add (hB.sub hc4)).abs) ((h1.const_mul 3).add (h0.const_mul 6)) point).trans
  erw [integral_add (h1.const_mul 3) (h0.const_mul 6),integral_const_mul,integral_const_mul]
  linarith [first_moment_le_sqrt r σ hs h0 h1 h2]

end Integration

end Polya
