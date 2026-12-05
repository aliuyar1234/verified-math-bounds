import Polya.Reconstruction
import Polya.WeakDual

open MeasureTheory
namespace Polya.Dual

def field (P : Poly) (r : ℝ) (Z : ℕ → ℝ) : ℝ :=
  ∑ j : Fin 36, evalPower (atLabel j P.toList) r * Z j

def homogeneous (P : Poly) (Z : ℕ → ℝ) : ℝ :=
  ∑ j : Fin 36, ((atLabel j P.toList).c0:ℝ) * Z j

private theorem dot_as_sum (v : ℕ → Int) (Z : ℕ → ℝ) :
    dotMoments v Z = ∑ j : Fin 36, (v j:ℝ) * Z j := by
  norm_num [dotMoments,Fin.sum_univ_succ,List.range_succ,List.map_append]
  ring

theorem field_reconstructs (L R : Poly) (A : Fin 6 → Poly) (n d k : ℕ)
    (hd : 0 < d) (u : ℝ) (Z : ℕ → ℝ) :
    let r := ((k:ℝ)+u)*n/d
    (∑ h : Fin 6, Polya.bern 5 h u * dotMoments (entryAt L R (A h) n d k h) Z) =
       120*(d:ℝ)^4*((1-u)*field L r Z + u*field R r Z +
         ∑ h : Fin 6, Polya.bern 5 h u*homogeneous (A h) Z) := by
  intro r
  simp_rw [dot_as_sum,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, cell_entry_reconstructs L R A n d k _ hd u]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  unfold field homogeneous
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [r,add_mul,mul_assoc]

private theorem integrable_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (b : Fin 6 → α → ℝ) (Z : α → ℕ → ℝ)
    (hi : ∀ h j, Integrable (fun x => b h x * Z x j) μ)
    (v : Fin 6 → ℕ → Int) :
    Integrable (fun x => ∑ h : Fin 6, b h x*dotMoments (v h) (Z x)) μ := by
  simp_rw [dot_as_sum,Finset.mul_sum,mul_left_comm (b _ _) (_:ℝ)]
  apply integrable_finsetSum
  intro h _
  apply integrable_finsetSum
  intro j _
  exact (hi h _).const_mul _

private theorem moment_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (b : Fin 6 → α → ℝ) (Z : α → ℕ → ℝ)
    (hi : ∀ h j, Integrable (fun x => b h x * Z x j) μ)
    (v : Fin 6 → ℕ → Int) :
    (∑ h : Fin 6, dotMoments (v h) (fun j => ∫ x, b h x*Z x j ∂μ)) =
      ∫ x, ∑ h : Fin 6, b h x*dotMoments (v h) (Z x) ∂μ := by
  simp_rw [dot_as_sum,Finset.mul_sum,mul_left_comm (b _ _) (_:ℝ)]
  rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ (fun j _ => (hi h j.val).const_mul _))]
  apply Finset.sum_congr rfl
  intro h _
  rw [integral_finsetSum _ (fun j _ => (hi h j.val).const_mul _)]
  simp only [integral_const_mul]

/-- The moment functional equals the integral of the original affine polynomial
on the entire cell, with the factor normalization restored. -/
theorem score_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Spec) (t : Bool) (k : ℕ) (u : α → ℝ) (Z : α → ℕ → ℝ)
    (hd : 0 < stepDen s t)
    (hi : ∀ (h : Fin 6) j, Integrable (fun x => Polya.bern 5 h (u x)*Z x j) μ)
    (L R : Poly) (A : Fin 6 → Poly) :
    let X := fun (h : Fin 6) j => ∫ x, Polya.bern 5 h (u x)*Z x j ∂μ
    score s t k X L R A = (∫ x,
      let r := ((k:ℝ)+u x)*stepNum s t/stepDen s t
      (1-u x)*field L r (Z x)+u x*field R r (Z x)+
        ∑ h : Fin 6, Polya.bern 5 h (u x)*homogeneous (A h) (Z x) ∂μ)/(scale:ℝ) := by
  intro X
  unfold score
  dsimp only [X]
  rw [moment_integral _ Z hi]
  simp_rw [field_reconstructs L R A _ _ _ hd]
  rw [integral_const_mul]
  have hne : (stepDen s t : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold den denominator scale
  push_cast
  field_simp
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm ((k:ℝ)+u x) (stepNum s t:ℝ)]

/-- Pointwise endpoint and homogeneous tests imply their weighted, integrated
cell constraint for continuum fields. This works in the radius and inverse-radius charts. -/
theorem local_score_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Spec) (t : Bool) (k : ℕ) (u : α → ℝ) (Z : α → ℕ → ℝ)
    (hd : 0 < stepDen s t) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hi : ∀ (h : Fin 6) j, Integrable (fun x => Polya.bern 5 h (u x)*Z x j) μ)
    (L R L' R' : Poly) (A A' : Fin 6 → Poly)
    (tests : ∀ᵐ x ∂μ,
      let r := ((k:ℝ)+u x)*stepNum s t/stepDen s t
      field L r (Z x) ≤ field L' r (Z x) ∧ field R r (Z x) ≤ field R' r (Z x) ∧
        ∀ h, homogeneous (A h) (Z x) ≤ homogeneous (A' h) (Z x)) :
    let X := fun (h : Fin 6) j => ∫ x, Polya.bern 5 h (u x)*Z x j ∂μ
    score s t k X L R A ≤ score s t k X L' R' A' := by
  intro X
  have hd' : 0 < den s t := by
    unfold den denominator scale
    positivity
  apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ den s t by exact_mod_cast hd'.le)
  dsimp only [X]
  rw [moment_integral _ Z hi, moment_integral _ Z hi]
  apply integral_mono_ae (integrable_pair _ Z hi _) (integrable_pair _ Z hi _)
  filter_upwards [tests] with x hx
  rw [field_reconstructs _ _ _ _ _ _ hd, field_reconstructs _ _ _ _ _ _ hd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr (hu x).2))
    (mul_le_mul_of_nonneg_left hx.2.1 (hu x).1)) ?_
  exact Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_left (hx.2.2 h) (Polya.bern_nonneg (hu x).1 (hu x).2 _ _)

end Polya.Dual

