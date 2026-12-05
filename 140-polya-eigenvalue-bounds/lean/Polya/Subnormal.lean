import Polya.OperatorInequalities

noncomputable section
namespace Polya

/-- A restriction of a normal operator to an invariant isometric copy
has a positive self-commutator, in quadratic-form order. -/
theorem subnormal_restriction {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (N : F →L[ℂ] F)
    (invariant : ∀ u, N (J u)=J (A u))
    (normal : N.adjoint ∘L N = N ∘L N.adjoint)
    (w : E) : ‖A.adjoint w‖^2 ≤ ‖A w‖^2 := by
  let L := J.toContinuousLinearMap
  have adj : A.adjoint w = L.adjoint (N.adjoint (J w)) := by
    apply ext_inner_left ℂ
    intro u
    rw [A.adjoint_inner_right,L.adjoint_inner_right,N.adjoint_inner_right]
    change inner ℂ (A u) w = inner ℂ (N (J u)) (J w)
    rw [invariant,J.inner_map_map]
  have equalNorm (v : F) : ‖N.adjoint v‖^2 = ‖N v‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    have eq := congrArg (fun T : F →L[ℂ] F => T v) normal
    change N.adjoint (N v) = N (N.adjoint v) at eq
    apply congrArg RCLike.re
    calc
      _ = inner ℂ v (N (N.adjoint v)) := by simpa using (N.adjoint.adjoint_inner_right v (N.adjoint v)).symm
      _ = inner ℂ v (N.adjoint (N v)) := congrArg _ eq.symm
      _ = _ := N.adjoint_inner_right v (N v)
  have op : ‖L.adjoint‖≤1 := by
    rw [ContinuousLinearMap.adjoint.norm_map L]
    apply L.opNorm_le_bound zero_le_one
    intro u; simpa [L] using (J.norm_map u).le
  have contract : ‖L.adjoint (N.adjoint (J w))‖ ≤ ‖N.adjoint (J w)‖ :=
    (L.adjoint.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right op (norm_nonneg _))
  rw [adj]
  exact (pow_le_pow_left₀ (norm_nonneg _) contract 2).trans_eq (by rw [equalNorm,invariant,J.norm_map])

end Polya

