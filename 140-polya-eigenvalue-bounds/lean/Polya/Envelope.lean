import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya
open Set Filter Topology

/-- Value of a compact family of affine trials. An additional zero trial can
be included to represent a positive part. -/
def envelope {X : Type*} (K : Set X) (F S : X → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun x => F x+t*S x) '' K)

theorem envelope_right_derivative {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (hne : K.Nonempty) {F S : X → ℝ}
    (hf : ContinuousOn F K) (hs : ContinuousOn S K) {x₀ : X}
    (hx : x₀ ∈ K) (hm : ∀ x ∈ K, F x ≤ F x₀)
    (hd : ∀ x ∈ K, F x = F x₀ → S x ≤ S x₀) :
    HasDerivWithinAt (envelope K F S) (S x₀) (Ioi 0) 0 := by
  let V := envelope K F S
  have bdd (t : ℝ) : BddAbove ((fun x => F x+t*S x) '' K) :=
    hk.bddAbove_image (hf.add (continuousOn_const.mul hs))
  have low (t : ℝ) : F x₀ + t*S x₀ ≤ V t :=
    le_csSup (bdd t) ⟨x₀,hx,rfl⟩
  have atZero : V 0 = F x₀ := by
    refine le_antisymm (csSup_le (hne.image _) ?_) (by simpa using low 0)
    rintro _ ⟨x,hx',rfl⟩
    simpa using hm x hx'
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  let bad := K ∩ {x | S x₀+ε/2 ≤ S x}
  have compactBad : IsCompact bad :=
    hs.upperSemicontinuousOn.isCompact_inter_preimage_Ici hk _
  have neighborhood : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∀ x ∈ K, F x+t*S x ≤ F x₀+t*(S x₀+ε/2) := by
    have good (x) (hx' : x ∈ K) (hh : x ∉ bad) (t : ℝ) (ht : 0 < t) :
        F x+t*S x ≤ F x₀+t*(S x₀+ε/2) := by
      have hh' : S x ≤ S x₀+ε/2 := le_of_lt (lt_of_not_ge (fun h => hh ⟨hx',h⟩))
      exact add_le_add (hm x hx') (mul_le_mul_of_nonneg_left hh' ht.le)
    by_cases empty : bad.Nonempty
    · obtain ⟨w,hw,hwmax⟩ := compactBad.exists_isMaxOn empty (hf.mono inter_subset_left)
      obtain ⟨z,hz,hzmax⟩ := hk.exists_isMaxOn hne hs
      have gap : F w < F x₀ := lt_of_le_of_ne (hm _ hw.1) (fun he => by
        have h := hd _ hw.1 he; have hw' : S x₀+ε/2 ≤ S w := hw.2; linarith)
      let C := |S z|+|S x₀+ε/2|+1
      have hC : 0 < C := by dsimp [C]; positivity
      refine ⟨(F x₀-F w)/C,div_pos (sub_pos.mpr gap) hC,?_⟩
      intro t ht htδ x hx'
      by_cases hh : x ∈ bad
      · have hb : F x ≤ F w := hwmax hh
        have ht' := (lt_div_iff₀ hC).mp htδ
        have hxC : S x-(S x₀+ε/2) ≤ C := by
          dsimp [C]; linarith [show S x ≤ S z from hzmax hx', le_abs_self (S z), neg_abs_le (S x₀+ε/2)]
        linarith [mul_le_mul_of_nonneg_left hxC ht.le]
      · exact good x hx' hh t ht
    · exact ⟨1,by norm_num,fun t ht _ x hx' => good x hx' (fun h => empty ⟨x,h⟩) t ht⟩
  obtain ⟨δ,hδ,hi⟩ := neighborhood
  refine ⟨δ,hδ,?_⟩
  intro t ht hdist
  change 0 < t at ht
  have htδ : t < δ := by simpa [Real.dist_eq,abs_of_pos ht] using hdist
  have up : V t ≤ F x₀+t*(S x₀+ε/2) := by
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx',rfl⟩
    exact hi t ht htδ x hx'
  rw [slope_def_field]
  change dist ((V t-V 0)/(t-0)) (S x₀) < ε
  rw [atZero,sub_zero, Real.dist_eq, abs_lt]
  have lb : S x₀ ≤ (V t-F x₀)/t := (le_div_iff₀ ht).mpr (by linarith [low t])
  have ub : (V t-F x₀)/t ≤ S x₀+ε/2 := (div_le_iff₀ ht).mpr (by linarith)
  constructor <;> linarith

end Polya
