import Dobrowolski.ExteriorPairs
import Dobrowolski.TraceFieldFloor

namespace Dobrowolski.TraceOrbit

open Finset Polynomial IntermediateField OrbitDescent
open scoped ComplexConjugate

noncomputable def onCircle (z : K) := (conjugates z).filter (fun x : K => ‖(x:ℂ)‖=1)

private theorem trace_real {x : K} (h : ‖(x:ℂ)‖=1) : ((traceValue x:K):ℂ).im=0 := by
  change ((x:ℂ)+(x:ℂ)⁻¹).im=0
  rw [Complex.inv_eq_conj h,Complex.add_im,Complex.conj_im,add_neg_cancel]

private theorem embedding_real {t : K} (σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ)
    (h : (σ (AdjoinSimple.gen ℚ t)).im=0) (u : ℚ⟮t⟯) : (σ u).im = 0 := by
  let c := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  let b := adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) t)
  have he : c.comp σ = σ := by
    apply b.algHom_ext
    change conj (σ (AdjoinSimple.gen ℚ t)) = σ (AdjoinSimple.gen ℚ t)
    apply Complex.ext <;> simp [h]
  have hu : conj (σ u)=σ u := DFunLike.congr_fun he u
  have hh := congrArg Complex.im hu
  rw [Complex.conj_im] at hh
  linarith

/-- At least half the unit-circle roots give distinct real embeddings of
the trace field. The finite set can be used directly in the lattice bound. -/
theorem real_embeddings_of_circle {z : K} (hr : IsConjRoot ℚ z⁻¹ z) (hz : z ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    ∃ r : Finset (ℚ⟮traceValue z⟯ →ₐ[ℚ] ℂ), (onCircle z).card ≤ 2*r.card ∧
      ∀ σ ∈ r, ∀ u, (σ u).im=0 := by
  classical
  let s := onCircle z
  let t := traceValue z
  let T := s.image traceValue
  let F := ℚ⟮t⟯
  have hcard : s.card ≤ 2*T.card := by
    calc s.card = ∑ v ∈ T, (s.filter (fun x => traceValue x=v)).card := card_eq_sum_card_image traceValue s
         _ ≤ ∑ _v ∈ T, 2 := by
           apply sum_le_sum
           intro v hv
           obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
           have hsub : s ⊆ conjugates z := filter_subset _ _
           have hle := card_le_card (filter_subset_filter (fun y => traceValue y=traceValue x) hsub)
           rw [trace_fiber hr (hsub hx) hz hnt] at hle
           exact hle.trans (card_le_two)
         _ = _ := by simp [Nat.mul_comm]
  have heach (v : T) : ∃ f : F →ₐ[ℚ] ℂ, f (AdjoinSimple.gen ℚ t) = (v.val:ℂ) := by
    obtain ⟨x,hx,he⟩ := mem_image.mp v.prop
    obtain ⟨σ,hσ⟩ := (mem_conjugates.mp (mem_filter.mp hx).1).exists_algEquiv
    let f := (IsScalarTower.toAlgHom ℚ K ℂ).comp (σ.toAlgHom.comp F.val)
    refine ⟨f,?_⟩
    change ((σ (z+z⁻¹):K):ℂ) = (v.val:ℂ)
    rw [map_add,map_inv₀,hσ,← he]
    rfl
  choose f hf using heach
  let r := univ.image f
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply (algebraMap K ℂ).injective
    exact (hf x).symm.trans ((DFunLike.congr_fun (congrArg (fun g : F →ₐ[ℚ] ℂ => g) he) _).trans (hf y))
  have hs : r.card = T.card := by simp [r,card_image_of_injective _ hinj]
  refine ⟨r,hs ▸ hcard,?_⟩
  intro σ hσ u
  obtain ⟨v,_,rfl⟩ := mem_image.mp hσ
  apply embedding_real (f v) _ u
  rw [hf]
  obtain ⟨x,hx,hxv⟩ := mem_image.mp v.prop
  rw [← hxv]
  exact trace_real (mem_filter.mp hx).2

end Dobrowolski.TraceOrbit
