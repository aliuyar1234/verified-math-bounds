import Polya.CoupledGram
import Polya.BernsteinIntegration

noncomputable section
namespace Polya.GramReplay
open MeasureTheory Bernstein
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem linear_integrable (v : List ℝ) (xs : List (X → ℝ)) (hi : ∀ f ∈ xs, Integrable f μ) :
    Integrable (fun t => evaluate v (xs.map (fun f=>f t))) μ := by
  induction v generalizing xs with
  | nil => simp [evaluate]
  | cons h tl ih =>
    cases xs with
    | nil => simp [evaluate]
    | cons f fs =>
      simp only [List.map_cons,evaluate]
      exact ((hi f (.head _)).const_mul h).add (ih fs (fun z hz=>hi z (.tail _ hz)))

theorem linear_integral (v : List ℝ) (xs : List (X → ℝ)) (hi : ∀ f ∈ xs, Integrable f μ) :
    evaluate v (xs.map (fun f=>∫ t, f t ∂μ)) = ∫ t, evaluate v (xs.map (fun f=>f t)) ∂μ := by
  induction v generalizing xs with
  | nil => simp [evaluate]
  | cons h tl ih =>
    cases xs with
    | nil => simp [evaluate]
    | cons f fs =>
      simp only [List.map_cons,evaluate]
      have ht z hz := hi z (List.mem_cons_of_mem f hz)
      rw [ih fs ht,integral_add ((hi f (.head _)).const_mul h) (linear_integrable tl fs ht),integral_const_mul]

private theorem scale_eval (v x : List ℝ) (s : ℝ) :
    evaluate v (x.map (s*·))=s*evaluate v x := by
  induction v generalizing x with
  | nil => simp [evaluate]
  | cons h v ih =>
    cases x with
    | nil => simp [evaluate]
    | cons t x => simp only [List.map_cons,evaluate,ih]; ring

/-- Positive homogeneous moment tests remain positive after integration
with a nonnegative Bernstein weight. -/
theorem integrated_gram (A : MatrixForms) (xs : List (X → ℝ)) (w : X→ℝ)
    (pos : ∀ᵐ t ∂μ, IsPositive A (xs.map (fun f=>f t)) ∧ 0≤w t)
    (finite : ∀ f∈xs, Integrable (fun t=>w t*f t) μ) :
    IsPositive A (xs.map (fun f=>∫ t, w t*f t ∂μ)) := by
  intro u
  let ys := xs.map fun f t=>w t*f t
  let q := A.map (quadraticEntry · u)
  have it : ∀ h∈ys, Integrable h μ := by
    intro h hh; obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hh; exact finite _ hf
  have eq := linear_integral q ys it
  change 0 ≤ evaluate q _
  rw [show (xs.map (fun f=>∫ t, w t*f t ∂μ)) = ys.map (fun f=>∫ t, f t ∂μ) by simp [ys,List.map_map,Function.comp_def],eq]
  apply integral_nonneg_of_ae
  filter_upwards [pos] with t hp
  have id : ys.map (fun f=>f t)=(xs.map (fun f=>f t)).map (w t*·) := by
    simp [ys,List.map_map,Function.comp_def]
  rw [id,scale_eval]
  exact mul_nonneg hp.2 (hp.1 u)

/-- Integrating an affine positive Gram against either linear Bernstein
weight yields the two coupled tests used on an interior shell. -/
theorem integrated_affine_gram {l u : ℝ} (hl : l<u) (r a b : X→ℝ)
    (bounds : ∀ᵐ t ∂μ, l≤r t ∧ r t≤u ∧ 0≤a t+r t*b t)
    (h0 : Integrable (fun t=>w0 l u (r t)*(a t+l*b t)) μ)
    (h1 : Integrable (fun t=>w1 l u (r t)/2*(a t+u*b t)) μ)
    (h2 : Integrable (fun t=>w1 l u (r t)/2*(a t+l*b t)) μ)
    (h3 : Integrable (fun t=>w2 l u (r t)*(a t+u*b t)) μ) :
    0 ≤ (∫ t, w0 l u (r t)*(a t+l*b t) ∂μ)+(∫ t, w1 l u (r t)/2*(a t+u*b t) ∂μ) ∧
    0 ≤ (∫ t, w1 l u (r t)/2*(a t+l*b t) ∂μ)+(∫ t, w2 l u (r t)*(a t+u*b t) ∂μ) := by
  rw [← integral_add h0 h1,← integral_add h2 h3]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [bounds] with t ht
    rw [← (affine_gram_split (r:=r t) hl (a t) (b t)).1]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht.2.1) (sub_nonneg.mpr hl.le)) ht.2.2
  · apply integral_nonneg_of_ae
    filter_upwards [bounds] with t ht
    rw [← (affine_gram_split (r:=r t) hl (a t) (b t)).2]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hl.le)) ht.2.2

end Polya.GramReplay

