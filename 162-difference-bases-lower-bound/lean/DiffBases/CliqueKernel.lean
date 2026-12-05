import DiffBases.KernelBudgets
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory Real Finset Set
open scoped ENNReal

namespace DiffBases

private noncomputable def atomic {n : ℕ} (x w : Fin n → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

private theorem atomic_probability {n : ℕ} {x w : Fin n → ℝ} (h : CliqueLaw x w) :
    IsProbabilityMeasure (atomic x w) := by
  constructor
  unfold atomic
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h.1 i),h.2.1,ENNReal.ofReal_one]

private theorem atomic_integral {n : ℕ} {x w : Fin n → ℝ} (h : CliqueLaw x w) (g : ℝ → ℝ) :
    (∫ y, g y ∂atomic x w) = ∑ i, g (x i)*w i := by
  unfold atomic
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (h.1 _)]
    apply sum_congr rfl
    intro i _
    ring
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private theorem atomic_modulus {n : ℕ} {x w : Fin n → ℝ} (h : CliqueLaw x w) (t : ℝ) :
    spectralModulus (atomic x w) t =
      sqrt (1-∑ p : Fin n × Fin n, shortCost t (x p.1,x p.2)*(w p.1*w p.2)) := by
  let c i := cos (t*x i)*w i
  let s i := sin (t*x i)*w i
  have he (p : Fin n × Fin n) : shortCost t (x p.1,x p.2)*(w p.1*w p.2) =
      w p.1*w p.2 - c p.1*c p.2 - s p.1*s p.2 := by
    by_cases h1 : w p.1=0
    · simp [c,s,h1]
    by_cases h2 : w p.2=0
    · simp [c,s,h2]
    simp only [shortCost,h.2.2 _ _ h1 h2,ite_true,c,s,mul_sub,cos_sub]
    ring
  simp only [spectralModulus,atomic_integral h,he,sum_sub_distrib,Fintype.sum_prod_type,← Finset.mul_sum,
    ← Finset.sum_mul,h.2.1,one_mul]
  congr 1
  dsimp only [c,s]; ring

private theorem sum_indices {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

open KernelGrid
open KernelGrid.Data
open Certificate

/-- Apply an outcome-dependent translate of a spectral majorant on each
terminal clique. The one-site test on the original density remains fixed. -/
theorem pruned_polynomial_bound {f φ : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 4000000/9737931 ≤ correlation f t)
    (hφ : Integrable φ (densityLaw f)) (p : KernelGrid.Polynomial) (hn : 0 < p.normalization)
    (valid : ∀ v ∈ p.modes, v.term.valid = true)
    (modes : ∀ v ∈ p.modes, present lineBudget v.frequency = true)
    (hclique : ∀ n : ℕ, ∀ (x w : Fin n → ℝ), CliqueLaw x w →
      ∃ (c e : ℝ), (e=1 ∨ e= -1) ∧ ∀ i, w i ≠ 0 → φ (x i) ≤ p.value (e*(x i-c))) :
    (∫ x, φ x ∂densityLaw f) ≤ (p.upper lineU:ℝ) := by
  let J := Fin p.modes.length
  let v (j : J) := p.modes[j.val]
  let ω (j : J) : ℝ := (v j).frequency
  let a (j : J) : ℝ := (v j).amplitudeBound/(p.normalization:ℝ)
  let u (j : J) : ℝ := lineU (v j).frequency
  let base : ℝ := ((p.zero:ℝ)+(p.shift:ℝ))/(p.normalization:ℝ)
  have hp : (0:ℝ) < p.normalization := by exact_mod_cast hn
  have hspec (j : J) : 0 < ω j ∧ 0 < u j ∧ 1-2*(4000000/9737931:ℝ)+
      2*(4000000/9737931)*(sin (ω j)/ω j) ≤ (u j)^2 := by
    have H := lookup_sound _ _ _ (by norm_num) lineBudget_sound (modes (v j) (List.getElem_mem ..))
    simpa only [ω,u,lineU,Rat.cast_div,Rat.cast_ofNat] using H
  have ha (j : J) : 0 ≤ a j := by
    have H := valid (v j) (List.getElem_mem ..)
    simp only [KernelTerm.valid,decide_eq_true_eq] at H
    exact div_nonneg (by exact_mod_cast H.1) hp.le
  have hfinite (n : ℕ) (x w : Fin n → ℝ) (hc : CliqueLaw x w) :
      (∑ i, φ (x i)*w i) ≤ base + ∑ j : J, a j*sqrt (1-
        ∑ q : Fin n × Fin n, shortCost (ω j) (x q.1,x q.2)*(w q.1*w q.2)) := by
    obtain ⟨c,e,he,H⟩ := hclique n x w hc
    let ν := atomic x w
    let : IsProbabilityMeasure ν := atomic_probability hc
    have hsum : (∑ i, φ (x i)*w i) ≤ ∫ y, p.value (e*(y-c)) ∂ν := by
      rw [show (∫ y, p.value (e*(y-c)) ∂ν) = _ from atomic_integral hc _]
      apply sum_le_sum
      intro i _
      by_cases hw : w i = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_right (H i hw) (hc.1 i)
    have hc' := p.spectral_bound_real hn valid ν (fun t ↦ spectralModulus ν t) (fun _ _ ↦ le_rfl) c e he
    apply hsum.trans (hc'.trans_eq ?_)
    rw [add_div,sum_indices,Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro j _
    dsimp only [a,ω,v,ν]
    rw [atomic_modulus hc]
    ring
  have H := spectral_test_of_density_floor hf hint hnn hi hfloor hφ base ω a u
    (fun j ↦ (hspec j).1) ha (fun j ↦ (hspec j).2.1)
    (fun j ↦ by linarith [(hspec j).2.2]) hfinite
  apply H.trans_eq
  unfold KernelGrid.Polynomial.upper
  simp only [Rat.cast_div,Rat.cast_add,Rat.cast_intCast,Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_mul]
  rw [add_div,sum_indices p.modes,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [a,u,v]
  ring

end DiffBases
