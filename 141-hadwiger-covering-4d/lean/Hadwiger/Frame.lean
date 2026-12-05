import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

open Set Matrix
open scoped Matrix BigOperators

namespace Hadwiger

abbrev Row := Fin 4 → ℝ
abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

/-- The polar of the difference body, in covector coordinates. -/
def widthPolar (K : Set Row) : Set Row :=
  {w | ∀ x ∈ K, ∀ y ∈ K, w ⬝ᵥ (x-y) ≤ 1}

theorem isCompact_widthPolar {K : Set Row} (hi : (interior K).Nonempty) :
    IsCompact (widthPolar K) := by
  obtain ⟨o, ho⟩ := hi
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
  let t := r/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hpt (i : Fin 4) : o + Pi.single i t ∈ K := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos ht]
    dsimp [t]
    linarith
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · have eq : widthPolar K = ⋂ (x : K) (y : K), {w : Row | w ⬝ᵥ (x.val-y.val) ≤ 1} := by
      ext w
      simp [widthPolar]
    rw [eq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1/t, fun w hw => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
    have hu := hw _ (hpt i) _ (interior_subset ho)
    have hl := hw _ (interior_subset ho) _ (hpt i)
    simp only [add_sub_cancel_left, dotProduct_single] at hu
    rw [show o - (o + Pi.single i t) = -Pi.single i t by abel,
      dotProduct_neg, dotProduct_single] at hl
    rw [Real.norm_eq_abs, le_div_iff₀ ht, ← abs_of_pos ht, ← abs_mul, abs_le]
    exact ⟨by linarith,hu⟩

theorem exists_positive_det {K : Set Row} (hk : IsCompact K) : ∃ A : Frame,
    (∀ i, A i ∈ widthPolar K) ∧ 0 < A.det := by
  obtain ⟨B,hB⟩ := hk.isBounded.exists_norm_le
  let L := 2 * (|B| + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  let A : Frame := Matrix.diagonal (fun _ => 1 / L)
  refine ⟨A, fun i x hx y hy => ?_, ?_⟩
  · have hd : A i = Pi.single i (1/L) := by
      ext j
      by_cases h : i = j <;> simp [A, Matrix.diagonal, Ne.symm, *]
    rw [hd, single_dotProduct, Pi.sub_apply, one_div, inv_mul_eq_div, div_le_one hL]
    have hbound (z : Row) (hz : z ∈ K) : |z i| ≤ |B| :=
      (norm_le_pi_norm z i).trans ((hB z hz).trans (le_abs_self B))
    dsimp [L]
    linarith [(abs_le.mp (hbound x hx)).2, (abs_le.mp (hbound y hy)).1]
  · simp [A,det_diagonal]
    positivity

/-- Among all maximizing matrices, take an extreme point of their compact
level set. Affinity in each row makes every row extreme in the width polar. -/
theorem exists_extreme_width_frame {K : Set Row} (hk : IsCompact K)
    (hi : (interior K).Nonempty) : ∃ M : Frame, 0 < M.det ∧
      (∀ i, M i ∈ (widthPolar K).extremePoints ℝ) ∧
      ∀ A : Frame, (∀ i, A i ∈ widthPolar K) → A.det ≤ M.det := by
  classical
  let S : Set Frame := Set.univ.pi (fun _ => widthPolar K)
  have compact : IsCompact S := isCompact_univ_pi (fun _ => isCompact_widthPolar hi)
  obtain ⟨P,hP,hpos⟩ := exists_positive_det hk
  have hPS : P ∈ S := mem_univ_pi.mpr hP
  have cont : Continuous (Matrix.det : Frame → ℝ) := continuous_id.matrix_det
  obtain ⟨D,hD,hmax⟩ := compact.exists_isMaxOn ⟨P,hPS⟩ cont.continuousOn
  let F := S ∩ {A : Frame | A.det = D.det}
  have compactF : IsCompact F := compact.inter_right (isClosed_eq cont continuous_const)
  let _ : LocallyConvexSpace ℝ Frame := inferInstanceAs (LocallyConvexSpace ℝ (Fin 4 → Row))
  obtain ⟨M,hM⟩ := compactF.extremePoints_nonempty ⟨D,hD,rfl⟩
  have hm : M.det = D.det := hM.1.2
  refine ⟨M, hm ▸ hpos.trans_le (hmax hPS), ?_, fun A hA => hm ▸ hmax (mem_univ_pi.mpr hA)⟩
  intro i
  refine ⟨mem_univ_pi.mp hM.1.1 i, ?_⟩
  intro v hv w hw hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  let V := M.updateRow i v
  let W := M.updateRow i w
  have upd {z : Row} (hz : z ∈ widthPolar K) : M.updateRow i z ∈ S := by
    apply mem_univ_pi.mpr
    intro k
    by_cases h : k = i
    · simpa [h] using hz
    · simpa [Matrix.updateRow_ne h] using mem_univ_pi.mp hM.1.1 k
  have hV := upd hv
  have hW := upd hw
  have detEq : a * V.det + b * W.det = D.det := by
    dsimp [V,W]
    rw [← hm, ← det_updateRow_smul, ← det_updateRow_smul, ← det_updateRow_add, he,
      updateRow_eq_self]
  have equalMax {p q : ℝ} (hp : p ≤ D.det) (hq : q ≤ D.det) {r s : ℝ}
      (hr : 0 < r) (hs : 0 < s) (hrs : r+s=1) (heq : r*p+s*q=D.det) : p = D.det := by
    by_contra h
    have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp h) hr
    nlinarith [mul_le_mul_of_nonneg_left hq hs.le, congrArg (· * D.det) hrs]
  have eqV : V.det = D.det := equalMax (hmax hV) (hmax hW) ha hb hab detEq
  have eqW : W.det = D.det := equalMax (hmax hW) (hmax hV) hb ha (by linarith) (by linarith)
  have eqMW : a • V + b • W = M := by
    ext k j
    by_cases hk' : k = i
    · subst k
      exact (by simpa [V,W] using congrFun he j)
    · change a * (M.updateRow i v k j) + b * (M.updateRow i w k j) = M k j
      rw [updateRow_ne hk',updateRow_ne hk',← add_mul,hab,one_mul]
  have eq := hM.2 (show V ∈ F from ⟨hV,eqV⟩) (show W ∈ F from ⟨hW,eqW⟩)
    ⟨a,b,ha,hb,hab,eqMW⟩
  simpa [V] using congrFun eq i

end Hadwiger
