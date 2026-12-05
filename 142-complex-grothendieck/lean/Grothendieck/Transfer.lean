import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory

namespace Grothendieck

abbrev Vectors (d : ℕ) := EuclideanSpace ℂ (Fin d)

def scalarForm {m n : ℕ} (M : Fin m → Fin n → ℂ) (a : Fin m → ℂ) (b : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, M i j * a i * star (b j)

def objective {m n : ℕ} (M X : Fin m → Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, M i j * X i j

def PhaseBound {m n : ℕ} (M : Fin m → Fin n → ℂ) (S : ℝ) : Prop :=
  ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
    ‖scalarForm M a b‖ ≤ S

def Gram {m n : ℕ} (X : Fin m → Fin n → ℂ) : Prop :=
  ∃ (d : ℕ) (u : Fin m → Vectors d) (v : Fin n → Vectors d),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ ∀ i j, X i j = inner ℂ (v j) (u i)

def IsGrothendieckBound (C : ℝ) : Prop :=
  ∀ (m n d : ℕ) (M : Fin m → Fin n → ℂ) (u : Fin m → Vectors d) (v : Fin n → Vectors d),
    (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) → ∀ S : ℝ, 0 ≤ S → PhaseBound M S →
      ‖∑ i, ∑ j, M i j * inner ℂ (v j) (u i)‖ ≤ C*S

/-- All vector objectives for matrices normalized by the phase bound one. -/
def normalizedValues : Set ℝ :=
  {r | ∃ (m n : ℕ) (M X : Fin m → Fin n → ℂ), PhaseBound M 1 ∧ Gram X ∧ r = ‖objective M X‖}

noncomputable def complexGrothendieckConstant : ℝ := sSup normalizedValues

theorem normalizedValues_nonempty : normalizedValues.Nonempty := by
  refine ⟨0, 0, 0, 0, 0, ?_, ?_, ?_⟩
  · intro a b ha hb
    simp [scalarForm]
  · exact ⟨0, 0, 0, (fun i => i.elim0), (fun j => j.elim0), (fun i => i.elim0)⟩
  · simp [objective]

theorem constant_le_of_bound {C : ℝ} (h : IsGrothendieckBound C) :
    complexGrothendieckConstant ≤ C := by
  apply csSup_le normalizedValues_nonempty
  rintro r ⟨m,n,M,X,hM,⟨d,u,v,hu,hv,hX⟩,rfl⟩
  simpa only [objective, hX, mul_one] using h m n d M u v hu hv 1 zero_le_one hM

private noncomputable def aligningPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private theorem aligningPhase_norm (z : ℂ) : ‖aligningPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [aligningPhase, hz]
  · simp [aligningPhase, hz]

private theorem mul_aligningPhase (z : ℂ) : z * aligningPhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [aligningPhase, ite_eq_right hz, ← mul_div_assoc]
  apply (div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz)).mpr
  change z * conj z = _
  rw [Complex.mul_conj', sq]

private theorem align_sum {k : ℕ} (c w : Fin k → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∑ i, c i * w i‖ ≤ ‖∑ i, c i * aligningPhase (c i)‖ := by
  simp_rw [mul_aligningPhase]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hw i) (norm_nonneg (c i)))

theorem PhaseBound.disks {m n : ℕ} {M : Fin m → Fin n → ℂ} {S : ℝ} (h : PhaseBound M S)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖scalarForm M a b‖ ≤ S := by
  let c i := ∑ j, M i j * star (b j)
  let a' i := aligningPhase (c i)
  let e j := ∑ i, M i j * a' i
  let b' j := star (aligningPhase (e j))
  have left (a₀ : Fin m → ℂ) : scalarForm M a₀ b = ∑ i, c i * a₀ i := by
    simp only [scalarForm, c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have right (b₀ : Fin n → ℂ) : scalarForm M a' b₀ = ∑ j, e j * star (b₀ j) := by
    simp only [scalarForm, e, Finset.sum_mul]
    exact Finset.sum_comm
  calc
    ‖scalarForm M a b‖ ≤ ‖scalarForm M a' b‖ := by simpa only [left] using align_sum c a ha
    _ ≤ ‖scalarForm M a' b'‖ := by
      simpa only [right, b', star_star] using align_sum e (fun j => star (b j)) (by simpa using hb)
    _ ≤ S := h _ _ (fun i => aligningPhase_norm _) (fun j => by simp [b', aligningPhase_norm])

/-- The expected value of a joint disk rounding obeys the same phase bound. -/
theorem PhaseBound.expectation {m n : ℕ} {M : Fin m → Fin n → ℂ} {S : ℝ}
    (h : PhaseBound M S) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin m → ℂ) (b : Ω → Fin n → ℂ)
    (ha : ∀ᵐ ω ∂μ, ∀ i, ‖a ω i‖ ≤ 1) (hb : ∀ᵐ ω ∂μ, ∀ j, ‖b ω j‖ ≤ 1) :
    ‖∫ ω, scalarForm M (a ω) (b ω) ∂μ‖ ≤ S := by
  have hbnd : ∀ᵐ ω ∂μ, ‖scalarForm M (a ω) (b ω)‖ ≤ S := by
    filter_upwards [ha, hb] with ω h₁ h₂
    exact h.disks _ _ h₁ h₂
  simpa using norm_integral_le_of_norm_le_const hbnd

private noncomputable def tensorVector {d e : ℕ} (x : Vectors d) (y : Vectors e) :
    Vectors (d*e) :=
  WithLp.toLp 2 (fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2)

private theorem tensor_inner {d e : ℕ} (x x' : Vectors d) (y y' : Vectors e) :
    inner ℂ (tensorVector x y) (tensorVector x' y') = inner ℂ x x' * inner ℂ y y' := by
  let f (p : Fin d × Fin e) := (x' p.1 * y' p.2) * star (x p.1 * y p.2)
  change (∑ k, f (finProdFinEquiv.symm k)) = _
  rw [finProdFinEquiv.symm.sum_comp f]
  simp only [f, Fintype.sum_prod_type, star_mul, PiLp.inner_apply,
    RCLike.inner_apply', Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = star (x i) * x' i * (star (y j) * y' j)
  ring

private theorem unit_of_inner {d : ℕ} (x : Vectors d) (h : inner ℂ x x = 1) : ‖x‖ = 1 := by
  have hs := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [h] at hs
  change ‖x‖^2 = 1 at hs
  nlinarith [norm_nonneg x]

private theorem inner_of_unit {d : ℕ} {x : Vectors d} (h : ‖x‖ = 1) : inner ℂ x x = 1 := by
  simp [inner_self_eq_norm_sq_to_K, h]

theorem Gram.mul {m n : ℕ} {X Y : Fin m → Fin n → ℂ} (hX : Gram X) (hY : Gram Y) :
    Gram (fun i j => X i j * Y i j) := by
  obtain ⟨d,u,v,hu,hv,hX⟩ := hX
  obtain ⟨e,s,t,hs,ht,hY⟩ := hY
  refine ⟨d*e,fun i => tensorVector (u i) (s i),fun j => tensorVector (v j) (t j),?_,?_,?_⟩
  · intro i
    apply unit_of_inner
    rw [tensor_inner, inner_of_unit (hu i), inner_of_unit (hs i), one_mul]
  · intro j
    apply unit_of_inner
    rw [tensor_inner, inner_of_unit (hv j), inner_of_unit (ht j), one_mul]
  · intro i j
    simp only [hX, hY, tensor_inner]

private noncomputable def conjVector {d : ℕ} (x : Vectors d) : Vectors d :=
  WithLp.toLp 2 (fun i => star (x i))

private theorem conj_inner {d : ℕ} (x y : Vectors d) :
    inner ℂ (conjVector x) (conjVector y) = star (inner ℂ x y) := by
  change (∑ i, star (y i) * star (star (x i))) = star (∑ i, y i * star (x i))
  simp [mul_comm]

theorem Gram.conj {m n : ℕ} {X : Fin m → Fin n → ℂ} (h : Gram X) :
    Gram (fun i j => star (X i j)) := by
  obtain ⟨d,u,v,hu,hv,hX⟩ := h
  refine ⟨d,fun i => conjVector (u i),fun j => conjVector (v j),?_,?_,?_⟩
  · intro i
    apply unit_of_inner
    rw [conj_inner, inner_of_unit (hu i), star_one]
  · intro j
    apply unit_of_inner
    rw [conj_inner, inner_of_unit (hv j), star_one]
  · intro i j
    simp only [conj_inner, hX]

def grade (k : ℕ) (z : ℂ) : ℂ := z * (z * star z)^k

theorem Gram.grade {m n : ℕ} {X : Fin m → Fin n → ℂ} (h : Gram X) (k : ℕ) :
    Gram (fun i j => Grothendieck.grade k (X i j)) := by
  induction k with
  | zero => simpa [Grothendieck.grade] using h
  | succ k ih => simpa [Grothendieck.grade, pow_succ, mul_assoc] using ih.mul (h.mul h.conj)

theorem Gram.norm_le_one {m n : ℕ} {X : Fin m → Fin n → ℂ} (h : Gram X) (i j) :
    ‖X i j‖ ≤ 1 := by
  obtain ⟨d,u,v,hu,hv,hX⟩ := h
  simpa only [hX, hu, hv, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (v j) (u i)


/-- Scalar kernels whose action on every Gram matrix obeys the phase bound. -/
def RoundingKernel (K : ℂ → ℂ) : Prop :=
  ∀ {m n : ℕ} (M X : Fin m → Fin n → ℂ), Gram X → ∀ S : ℝ, PhaseBound M S →
    ‖objective M (fun i j => K (X i j))‖ ≤ S

theorem roundingKernel_of_joint {K : ℂ → ℂ}
    (hK : ∀ {m n : ℕ} (X : Fin m → Fin n → ℂ), Gram X →
      ∃ (Ω : Type) (_meas : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∃ (a : Ω → Fin m → ℂ) (b : Ω → Fin n → ℂ),
          (∀ᵐ ω ∂μ, ∀ i, ‖a ω i‖ ≤ 1) ∧ (∀ᵐ ω ∂μ, ∀ j, ‖b ω j‖ ≤ 1) ∧
          ∀ i j, Integrable (fun ω => a ω i * star (b ω j)) μ ∧
            K (X i j) = ∫ ω, a ω i * star (b ω j) ∂μ) : RoundingKernel K := by
  intro m n M X hX S hS
  obtain ⟨Ω,meas,μ,hμ,a,b,ha,hb,hc⟩ := hK X hX
  let : MeasurableSpace Ω := meas
  let : IsProbabilityMeasure μ := hμ
  have intg i j : Integrable (fun ω => M i j * (a ω i * star (b ω j))) μ :=
    (hc i j).1.const_mul _
  have hid : (∫ ω, scalarForm M (a ω) (b ω) ∂μ) = objective M (fun i j => K (X i j)) := by
    unfold scalarForm objective
    simp_rw [mul_assoc]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => intg i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => intg i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, (hc i j).2]
  rw [← hid]
  exact hS.expectation μ a b ha hb

private theorem objective_bound {m n : ℕ} (M X : Fin m → Fin n → ℂ) (hX : Gram X) :
    ‖objective M X‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hX.norm_le_one i j) (norm_nonneg _)

/-- Isolate the linear coefficient and pay the absolute sum of all higher grades. -/
theorem kernel_transfer {K : ℂ → ℂ} {lead tail : ℝ} {c : ℕ → ℂ}
    (hK : RoundingKernel K) (hmass : HasSum (fun k => ‖c k‖) tail)
    (hgain : 0 < lead-tail)
    (hseries : ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun k => c k * grade (k+1) z) (K z - (lead : ℂ)*z)) :
    IsGrothendieckBound ((lead-tail)⁻¹) := by
  intro m n d M u v hu hv S _ hS
  let X i j := inner ℂ (v j) (u i)
  have hX : Gram X := ⟨d,u,v,hu,hv,fun _ _ => rfl⟩
  let vals : Set ℝ := {r | ∃ Y, Gram Y ∧ r = ‖objective M Y‖}
  have hne : vals.Nonempty := ⟨_,X,hX,rfl⟩
  have hbd : BddAbove vals := by
    refine ⟨∑ i, ∑ j, ‖M i j‖,?_⟩
    rintro r ⟨Y,hY,rfl⟩
    exact objective_bound M Y hY
  let B := sSup vals
  have hmax {Y} (hY : Gram Y) : ‖objective M Y‖ ≤ B := le_csSup hbd ⟨Y,hY,rfl⟩
  have ht : 0 ≤ tail := hmass.nonneg (fun _ => norm_nonneg _)
  have hl : 0 < lead := by linarith
  have hstep {Y} (hY : Gram Y) : lead * ‖objective M Y‖ ≤ S + tail*B := by
    let T k := objective M (fun i j => grade (k+1) (Y i j))
    let Z := objective M (fun i j => K (Y i j))
    have hsum : HasSum (fun k => c k * T k) (Z - (lead : ℂ)*objective M Y) := by
      have aux := hasSum_sum (s := Finset.univ) (fun (i : Fin m) _ =>
        hasSum_sum (s := Finset.univ) (fun (j : Fin n) _ =>
          (hseries (Y i j) (hY.norm_le_one i j)).mul_left (M i j)))
      simpa only [T, Z, objective, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
        mul_left_comm] using aux
    have hrem := hsum.norm_le_of_bounded (hmass.mul_right B) (fun k => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hmax (hY.grade (k+1))) (norm_nonneg _))
    have htri := norm_sub_le Z (Z - (lead : ℂ)*objective M Y)
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le] at htri
    exact htri.trans (add_le_add (hK M Y hY S hS) hrem)
  have hB : B ≤ (S+tail*B)/lead := by
    apply csSup_le hne
    rintro r ⟨Y,hY,rfl⟩
    apply (le_div_iff₀ hl).mpr
    simpa only [mul_comm] using hstep hY
  have hB' : B ≤ S/(lead-tail) := by
    apply (le_div_iff₀ hgain).mpr
    have := (le_div_iff₀ hl).mp hB
    linarith
  simpa only [div_eq_inv_mul, objective, X] using (hmax hX).trans hB'

end Grothendieck
