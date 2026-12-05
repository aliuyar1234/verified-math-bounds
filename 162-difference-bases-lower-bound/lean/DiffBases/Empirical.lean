import DiffBases.Pruning
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Finset

namespace DiffBases

/-- Linear one-site and two-site tests valid for all finite short cliques
extend to any finite input by pruning. -/
theorem finite_pruning_test {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (u : ι → ℝ) (v : ι × ι → ℝ) (M : ℝ)
    (test : ∀ w, CliqueLaw x w →
      (∑ i, u i * w i) + (∑ p : ι × ι, v p * (shortMoments x w).2 p) ≤ M)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) :
    (∑ i, u i * w i) + (∑ p : ι × ι, v p * (shortMoments x w).2 p) ≤ M := by
  let score (s : (ι → ℝ) × (ι × ι → ℝ)) :=
    (∑ i, u i * s.1 i) + (∑ p, v p * s.2 p)
  have lin (s t : (ι → ℝ) × (ι × ι → ℝ)) (a b : ℝ) :
      score (a • s + b • t) = a*score s+b*score t := by
    dsimp [score]
    simp only [mul_add,Finset.sum_add_distrib]
    simp_rw [mul_left_comm (u _) a,mul_left_comm (u _) b,mul_left_comm (v _) a,
      mul_left_comm (v _) b,← Finset.mul_sum]
    ring
  have convex : Convex ℝ {s | score s ≤ M} := by
    intro s hs t ht a b ha hb hab
    change score (a • s+b • t) ≤ M
    rw [lin]
    change score s ≤ M at hs
    change score t ≤ M at ht
    nlinarith [mul_le_mul_of_nonneg_left hs ha,mul_le_mul_of_nonneg_left ht hb,
      congrArg (·*M) hab]
  have sub : shortMoments x '' {q | CliqueLaw x q} ⊆ {s | score s ≤ M} := by
    rintro _ ⟨q,hq,rfl⟩
    exact test q hq
  exact convexHull_min sub convex (finite_line_pruning x w hw hm)

private theorem empirical_average {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ (μ.prod μ))
    (hdiag : ∀ a, ψ (a,a) = 0) (n : ℕ) (M : ℝ)
    (h : ∀ x : Fin n → ℝ,
      (n : ℝ)*(∑ i, φ (x i)) + ∑ i, ∑ j, ψ (x i,x j) ≤ (n:ℝ)^2*M) :
    (n : ℝ)^2 * (∫ x, φ x ∂μ) + (n : ℝ)*((n : ℝ)-1)*(∫ p, ψ p ∂μ.prod μ) ≤ (n:ℝ)^2*M := by
  let P := Measure.infinitePi (fun _ : Fin n ↦ μ)
  have eval1 (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P μ :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  have eval2 (i j : Fin n) (hij : i ≠ j) :
      MeasurePreserving (fun x : Fin n → ℝ ↦ (x i,x j)) P (μ.prod μ) :=
    ⟨by fun_prop,Measure.infinitePi_map_eval_prod hij⟩
  have int1 (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ φ (x i)) P :=
    (eval1 i).integrable_comp_of_integrable hφ
  have int2 (i j : Fin n) : Integrable (fun x : Fin n → ℝ ↦ ψ (x i,x j)) P := by
    by_cases hij : i=j
    · subst j; simp [hdiag]
    · exact (eval2 i j hij).integrable_comp_of_integrable hψ
  have val1 (i : Fin n) : (∫ x, φ (x i) ∂P) = ∫ y, φ y ∂μ := by
    rw [← (eval1 i).map_eq,integral_map (eval1 i).measurable.aemeasurable]
    simpa [(eval1 i).map_eq] using hφ.aestronglyMeasurable
  have val2 (i j : Fin n) : (∫ x, ψ (x i,x j) ∂P) =
      if i=j then 0 else ∫ p, ψ p ∂μ.prod μ := by
    by_cases h : i=j
    · subst j; simp [hdiag]
    · simp only [h, ↓reduceIte]
      rw [← (eval2 i j h).map_eq,integral_map (eval2 i j h).measurable.aemeasurable]
      simpa [(eval2 i j h).map_eq] using hψ.aestronglyMeasurable
  have hv : ∀ x : Fin n → ℝ, (n : ℝ)*(∑ i, φ (x i)) + ∑ i, ∑ j, ψ (x i,x j) ≤ (n:ℝ)^2*M := h
  have hm := integral_mono (μ:=P)
    (((integrable_finsetSum univ (fun i _ ↦ int1 i)).const_mul (n:ℝ)).add
      (integrable_finsetSum univ (fun i _ ↦ integrable_finsetSum univ (fun j _ ↦ int2 i j))))
    (integrable_const ((n:ℝ)^2*M)) hv
  change (∫ x, (n : ℝ)*(∑ i, φ (x i)) + ∑ i, ∑ j, ψ (x i,x j) ∂P) ≤ _ at hm
  rw [integral_add ((integrable_finsetSum univ (fun i _ ↦ int1 i)).const_mul _)
    (integrable_finsetSum univ (fun i _ ↦ integrable_finsetSum univ (fun j _ ↦ int2 i j))),
    integral_const_mul,integral_finsetSum _ (fun i _ ↦ int1 i),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum univ (fun j _ ↦ int2 i j))] at hm
  have inner (i : Fin n) : (∫ x, ∑ j : Fin n, ψ (x i,x j) ∂P) =
      ∑ j : Fin n, if i=j then 0 else ∫ p, ψ p ∂μ.prod μ := by
    rw [integral_finsetSum _ (fun j _ ↦ int2 i j)]
    simp only [val2]
  simp only [inner,val1] at hm
  have hn (i : Fin n) : 1 ≤ n := by have := i.isLt; omega
  have row (i : Fin n) : (∑ j : Fin n, if i=j then 0 else ∫ p, ψ p ∂μ.prod μ) =
      ((n:ℝ)-1)*(∫ p, ψ p ∂μ.prod μ) := by
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
    simp only [ite_true,zero_add]
    rw [Finset.sum_congr (g:=fun _ ↦ ∫ p, ψ p ∂μ.prod μ) rfl
      (fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm])]
    simp [Finset.card_erase_of_mem,Nat.cast_sub (hn i)]
  simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_const,probReal_univ,one_smul] at hm
  nlinarith

/-- Empirical measures transfer a finite inequality to an arbitrary probability
law. Only integrability and a zero diagonal are needed. -/
theorem empirical_transfer {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ (μ.prod μ))
    (hdiag : ∀ a, ψ (a,a) = 0) (M : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ x : Fin n → ℝ,
      (n : ℝ)*(∑ i, φ (x i)) + ∑ i, ∑ j, ψ (x i,x j) ≤ (n:ℝ)^2*M) :
    (∫ x, φ x ∂μ) + (∫ p, ψ p ∂μ.prod μ) ≤ M := by
  let a := ∫ x, φ x ∂μ
  let b := ∫ p, ψ p ∂μ.prod μ
  change a+b ≤ M
  by_contra! hbad
  have hg : 0 < a+b-M := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (|b|/(a+b-M))
  let n := k+1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu := empirical_average hφ hψ hdiag n M (h n hn)
  change (n:ℝ)^2*a + n*((n:ℝ)-1)*b ≤ n^2*M at hu
  have hkb := (div_lt_iff₀ hg).mp hk
  have hk' : (k : ℝ) < n := by dsimp [n]; push_cast; linarith
  have hv : 0 < (n : ℝ)*(a+b-M)-b := by nlinarith [le_abs_self b,mul_lt_mul_of_pos_right hk' hg]
  nlinarith [mul_pos hn' hv]

/-- Test unit-diameter finite laws only. The conclusion holds for arbitrary
real probability measures, including measures with atoms at the interval ends. -/
theorem line_pruning_transfer {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (hφ : Integrable φ μ) (hψ : Integrable ψ (μ.prod μ))
    (hdiag : ∀ a, ψ (a,a) = 0) (hfar : ∀ a b, 1 < |a-b| → ψ (a,b) = 0) (M : ℝ)
    (test : ∀ n : ℕ, ∀ (x w : Fin n → ℝ), CliqueLaw x w →
      (∑ i, φ (x i)*w i) + (∑ p : Fin n × Fin n, ψ (x p.1,x p.2)*(w p.1*w p.2)) ≤ M) :
    (∫ x, φ x ∂μ) + (∫ p, ψ p ∂μ.prod μ) ≤ M := by
  apply empirical_transfer hφ hψ hdiag M
  intro n hn x
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let w (_ : Fin n) : ℝ := 1/n
  have eqs (u : Fin n → ℝ) (p : Fin n × Fin n) :
      ψ (x p.1,x p.2)*(shortMoments x u).2 p = ψ (x p.1,x p.2)*(u p.1*u p.2) := by
    obtain ⟨i,j⟩ := p
    by_cases h : i=j
    · subst j; simp [hdiag]
    by_cases h' : |x i-x j| ≤ 1
    · simp [shortMoments,h,h']
    · simp [hfar _ _ (lt_of_not_ge h')]
  have hm : ∑ i, w i = 1 := by simp [w,hn'.ne']
  have h := finite_pruning_test x (fun i ↦ φ (x i)) (fun p ↦ ψ (x p.1,x p.2)) M
    (fun u hu ↦ by simpa only [eqs] using test n x u hu) w (fun _ ↦ by dsimp [w]; positivity) hm
  simp only [eqs,w,← Finset.sum_mul,Fintype.sum_prod_type] at h
  field_simp at h
  nlinarith only [h]

end DiffBases
