import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Compact minimization with the strict energy penalty used in the two face descents. -/

namespace SpencerDiscrepancy

open Set

theorem compact_descent_of_comparison {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hsub : L ⊆ K) {a : X} (ha : a ∈ K)
    (F E : X → ℝ) (hF : ContinuousOn F K) (hE : ContinuousOn E K)
    {M : ℝ} (hM : ∀ x ∈ K, E x-E a ≤ M)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hmove : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x ∈ K, F x-ε*E x ≤ F a-ε*E a → x ∉ L → ∃ u ∈ K, ∃ v ∈ K,
      (F u-ε*E u)+(F v-ε*E v) < 2*(F x-ε*E x)) :
    ∃ x ∈ L, F x ≤ F a := by
  have select (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ ε₀) : ∃ x ∈ L, F x ≤ F a + ε*M := by
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn ⟨a,ha⟩ (hF.sub (continuousOn_const.mul hE) :
      ContinuousOn (fun x ↦ F x-ε*E x) K)
    have hxl : x ∈ L := by
      by_contra hn
      obtain ⟨u,hu,v,hv,hlt⟩ := hmove ε hε hsmall x hx (isMinOn_iff.mp hmin a ha) hn
      have h₁ := isMinOn_iff.mp hmin u hu
      have h₂ := isMinOn_iff.mp hmin v hv
      simp only [Pi.sub_apply] at h₁ h₂
      linarith
    have hc := isMinOn_iff.mp hmin a ha
    simp only [Pi.sub_apply] at hc
    exact ⟨x,hxl,by linarith [mul_le_mul_of_nonneg_left (hM x hx) hε.le]⟩
  obtain ⟨y,hy,_⟩ := select ε₀ hε₀ le_rfl
  obtain ⟨x,hx,hmin⟩ := hL.exists_isMinOn ⟨y,hy⟩ (hF.mono hsub)
  refine ⟨x,hx,?_⟩
  by_contra! hgap
  have hM' : 0 ≤ M := by simpa using hM a ha
  have hpos : 0 < M+1 := by linarith
  let ε := (F x-F a)/(M+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) hpos
  obtain ⟨z,hz,hz'⟩ := select (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)
  have hh := mul_le_mul_of_nonneg_right (min_le_left ε ε₀) hM'
  have he : ε*(M+1)=F x-F a := div_mul_cancel₀ _ hpos.ne'
  linarith [isMinOn_iff.mp hmin z hz]

theorem compact_descent {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hsub : L ⊆ K) {a : X} (ha : a ∈ K)
    (F E : X → ℝ) (hF : ContinuousOn F K) (hE : ContinuousOn E K)
    {M : ℝ} (hM : ∀ x ∈ K, E x-E a ≤ M)
    (hmove : ∀ ε : ℝ, 0 < ε → ∀ x ∈ K, x ∉ L → ∃ u ∈ K, ∃ v ∈ K,
      (F u-ε*E u)+(F v-ε*E v) < 2*(F x-ε*E x)) :
    ∃ x ∈ L, F x ≤ F a := by
  exact compact_descent_of_comparison hK hL hsub ha F E hF hE hM 1 one_pos
    (fun ε hε _ x hx _ hx' ↦ hmove ε hε x hx hx')

end SpencerDiscrepancy
