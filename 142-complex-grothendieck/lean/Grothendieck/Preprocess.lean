import Grothendieck.Transfer

open scoped InnerProductSpace BigOperators ComplexConjugate

namespace Grothendieck

theorem Gram.neg {m n : ℕ} {X : Fin m → Fin n → ℂ} (h : Gram X) :
    Gram (fun i j => -X i j) := by
  obtain ⟨d,u,v,hu,hv,hX⟩ := h
  exact ⟨d,fun i => -(u i),v,fun i => by simp [hu],hv,fun i j => by simp [hX]⟩

private noncomputable def join {d e : ℕ} (u : Vectors d) (v : Vectors e) : Vectors (d+e) :=
  WithLp.toLp 2 (Fin.addCases (fun i => u i) (fun j => v j))

private theorem join_inner {d e : ℕ} (u u' : Vectors d) (v v' : Vectors e) :
    inner ℂ (join u v) (join u' v') = inner ℂ u u' + inner ℂ v v' := by
  simp only [PiLp.inner_apply, join]
  rw [Fin.sum_univ_add]
  simp

private noncomputable def mixtureVector {d e : ℕ} (p : ℝ) (u : Vectors d) (v : Vectors e) :
    Vectors (d+e) := join ((Real.sqrt (1-p) : ℂ) • u) ((Real.sqrt p : ℂ) • v)

private theorem mixture_inner {d e : ℕ} (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (u u' : Vectors d) (v v' : Vectors e) :
    inner ℂ (mixtureVector p u v) (mixtureVector p u' v') =
      (1-(p : ℂ))*inner ℂ u u' + p*inner ℂ v v' := by
  simp only [mixtureVector, join_inner, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hq), Complex.ofReal_sub, Complex.ofReal_one]

private theorem mixture_norm {d e : ℕ} (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (u : Vectors d) (v : Vectors e) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖mixtureVector p u v‖ = 1 := by
  have hh : inner ℂ (mixtureVector p u v) (mixtureVector p u v) = 1 := by
    rw [mixture_inner p hp hq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu, hv]
    simp
  have hs := norm_sq_eq_re_inner (𝕜 := ℂ) (mixtureVector p u v)
  rw [hh] at hs
  change ‖mixtureVector p u v‖^2 = 1 at hs
  nlinarith [norm_nonneg (mixtureVector p u v)]

theorem Gram.mix {m n : ℕ} {X Y : Fin m → Fin n → ℂ} (hX : Gram X) (hY : Gram Y)
    (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    Gram (fun i j => (1-(p : ℂ))*X i j + p*Y i j) := by
  obtain ⟨d,u,v,hu,hv,hX⟩ := hX
  obtain ⟨e,s,t,hs,ht,hY⟩ := hY
  refine ⟨d+e,fun i => mixtureVector p (u i) (s i),fun j => mixtureVector p (v j) (t j),
    fun i => mixture_norm p hp hq _ _ (hu i) (hs i),
    fun j => mixture_norm p hp hq _ _ (hv j) (ht j),?_⟩
  intro i j
  simp only [hX, hY, mixture_inner p hp hq]

/-- Covariance rule for the linear and cubic tensor inputs with opposite signs. -/
theorem Gram.preprocess {m n : ℕ} {X : Fin m → Fin n → ℂ} (hX : Gram X)
    (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    Gram (fun i j => X i j * (1-(p : ℂ)-p*(X i j*star (X i j)))) := by
  convert! hX.mix (hX.grade 1).neg p hp hq using 1
  funext i j
  unfold Grothendieck.grade
  ring

end Grothendieck
