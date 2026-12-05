import Polya.PlanarSpectrum

noncomputable section
namespace Polya.PlanarRows
open Set Filter Topology Finset
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (p : PlanarRows E F)

/-- Summing the diagonal commutators removes all internal transitions
and leaves exactly the low-to-high inverse-energy trace budget. -/
theorem inverse_tail (s : Finset ℕ) {w κ : ℝ} (hw : 0≤w) (hκ : 0≤κ) (normalization : κ*w=1)
    (weyl : Tendsto (fun t=>p.counting t/t) atTop (𝓝 w)) :
    κ*(∑ i ∈ s, ∑' j : ↥((s:Set ℕ)ᶜ), p.transition i j) ≤ 4 := by
  classical
  let A : ℕ → ℝ := fun i=>∑ j ∈ s, p.transition i j
  let B := fun i=>∑' j : ↥((s:Set ℕ)ᶜ), p.transition i j
  have row i : A i+B i=p.a i := by
    have H : HasSum (p.transition i) (p.a i) := p.diagonal i
    have S := H.summable
    have h := (S.subtype (s:Set ℕ)).tsum_add_tsum_compl (S.subtype ((s:Set ℕ)ᶜ))
    have eq : (∑' j : ↥s, p.transition i j) = A i := by
      rw [tsum_fintype]; exact Finset.sum_coe_sort s (p.transition i)
    change (∑' j : ↥s, p.transition i j)+B i = ∑' j, p.transition i j at h
    rw [eq] at h
    exact h.trans H.tsum_eq
  have skew (i j) : p.transition i j = -p.transition j i := by
    simp only [transition]; rw [p.sym i j]; ring
  have internal : ∑ i ∈ s, A i=0 := by
    have h : (∑ i ∈ s, A i) = -(∑ i ∈ s, A i) := by
      unfold A
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _=>skew j i
    linarith
  have add := Finset.sum_congr (s₁:=s) rfl (fun i _=>row i)
  rw [Finset.sum_add_distrib,internal,zero_add] at add
  change κ*(∑ i ∈ s, B i)≤4
  rw [add]
  have h := mul_le_mul_of_nonneg_left (p.inverse_trace s hw weyl) hκ
  nlinarith only [h,normalization]

/-- The full planar polynomial Gram test follows for arbitrary values of
the two test functions on the low spectrum, including every polynomial. -/
theorem inverse_polynomial_test (s : Finset ℕ) {w κ : ℝ} (hw : 0≤w) (hκ : 0≤κ)
    (norm : κ*w=1) (weyl : Tendsto (fun t=>p.counting t/t) atTop (𝓝 w))
    (ordered : ∀ i∈s, ∀ j∉s, p.e i≤p.e j) (u v : ℕ→ℝ) :
    κ*(∑ i∈s, ∑' j : ↥((s:Set ℕ)ᶜ),
      (2*u i+2*v i-p.e i*(u i)^2-p.e j*(v i)^2)*((p.e j-p.e i)*p.X i j)) ≤ 4 := by
  apply le_trans _ (p.inverse_tail s hw hκ norm weyl)
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Finset.sum_le_sum
  intro i hi
  let f := fun j=>(2*u i+2*v i-p.e i*(u i)^2-p.e j*(v i)^2)*((p.e j-p.e i)*p.X i j)
  have summ : Summable f := by
    have H := ((p.first i).summable.mul_left (2*u i+2*v i-p.e i*(u i)^2-p.e i*(v i)^2)).sub
      ((p.second i).summable.mul_left ((v i)^2))
    convert H using 1
    funext j; dsimp [f]; ring
  let I := {j : ℕ // j∉s}
  have sf : Summable (fun j : I => f j) := summ.subtype ((s:Set ℕ)ᶜ)
  have sg : Summable (fun j : I => p.transition i j) := (p.diagonal i).summable.subtype ((s:Set ℕ)ᶜ)
  apply Summable.tsum_le_tsum (L := SummationFilter.unconditional I) _ sf sg
  intro j
  have square (e a : ℝ) (he : 0<e) : 2*a-e*a^2≤e⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ he]; nlinarith [sq_nonneg (1-e*a)]
  have test : 2*u i+2*v i-p.e i*(u i)^2-p.e j*(v i)^2≤(p.e i)⁻¹+(p.e j)⁻¹ := by
    linarith [square _ (u i) (p.pos i),square _ (v i) (p.pos j)]
  have m := mul_le_mul_of_nonneg_right test (mul_nonneg (sub_nonneg.mpr (ordered i hi j j.2)) (p.xpos i j))
  simpa [f,transition,mul_assoc] using m

end Polya.PlanarRows

