import Polya.FourthMoment

noncomputable section
namespace Polya
open MeasureTheory

/-- The measured directions and normalized Fourier states may vary with
frequency. Their fourth-current bounds follow from the contraction test
at each frequency and the single signed trace identity. -/
theorem signed_fourth_from_operators {X E F : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (T : X → E →ₗᵢ[ℝ] F) (w : X → E) (r : X → ℝ)
    (hr : ∀ x, 0≤r x) (hA : ∀ u, ‖A u‖≤‖u‖) (hw : ∀ x, ‖w x‖=1)
    (sym : ∀ x u, A.adjoint (T x u)=(T x).toContinuousLinearMap.adjoint (A u)) :
    let a := fun x => (T x).toContinuousLinearMap.adjoint (A (w x))
    let B := fun x => A.adjoint (A (w x))
    let p := fun x => inner ℝ (w x) (a x)
    let σ := fun x => ‖A (w x)‖^2-(p x)^2
    let d := fun x => inner ℝ (B x) (a x)
    let b₂ := fun x => ‖B x‖^2
    Integrable σ ν → Integrable (fun x=>r x*σ x) ν →
    Integrable (fun x=>(r x)^2*σ x) ν → Integrable (fun x=>r x*(p x)^3) ν →
    Integrable (fun x=>(p x)^4) ν → Integrable (fun x=>r x*d x) ν → Integrable b₂ ν →
    (∫ x, r x*d x ∂ν) = (∫ x, b₂ x ∂ν) →
    |∫ x, r x*(p x)^3-(p x)^4 ∂ν| ≤
      3*Real.sqrt ((∫ x, σ x ∂ν)*(∫ x, (r x)^2*σ x ∂ν))+6*(∫ x, σ x ∂ν) := by
  dsimp only
  intro i0 i1 i2 i3 i4 id iB link
  have pq x := fourth_current_local A (T x) hA (sym x) (w x) (hw x)
  dsimp only at pq
  apply signed_fourth_moment _ _ _ _ _ hr _ _ _ i0 i1 i2 i3 i4 id iB link
  · intro x; linarith [(pq x).2.1,(pq x).2.2]
  · exact fun x=>(pq x).1
  · intro x
    rw [abs_of_nonneg (pq x).2.1]
    exact (pq x).2.2

end Polya

