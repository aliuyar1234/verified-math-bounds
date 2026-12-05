import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya
open Set Filter Topology

/-- A trial is a k-dimensional subspace. Its cost is its largest Rayleigh
quotient. The bounded trials at radius R form a subset of all trials. -/
def minMax {T : Type*} (cost : T → ℝ) (trials : Set T) : ℝ := sInf (cost '' trials)

theorem minMax_mono {T : Type*} {cost : T → ℝ} {a b : Set T} (hab : a ⊆ b)
    (ha : a.Nonempty) (hb : BddBelow (cost '' b)) :
    minMax cost b ≤ minMax cost a :=
  csInf_le_csInf hb (ha.image cost) (Set.image_mono hab)

/-- Bounded trial subspaces approximate each global trial from above in cost.
This is the variational content of compactly supported form-core approximation. -/
theorem minMax_exhaustion {T : Type*} (cost : T → ℝ) (all : Set T) (ball : ℕ → Set T)
    (hsub : ∀ R, ball R ⊆ all) (hnest : Monotone ball)
    (hne : ∀ R, (ball R).Nonempty) (hb : BddBelow (cost '' all))
    (hcore : ∀ u ∈ all, ∀ ε : ℝ, 0 < ε → ∃ R v, v ∈ ball R ∧ cost v < cost u + ε) :
    Antitone (fun R => minMax cost (ball R)) ∧
    Tendsto (fun R => minMax cost (ball R)) atTop (𝓝 (minMax cost all)) := by
  have lower (R) := minMax_mono (cost := cost) (hsub R) (hne R) hb
  have bounded (R) : BddBelow (cost '' ball R) := hb.mono (Set.image_mono (hsub R))
  refine ⟨fun i j hij => minMax_mono (hnest hij) (hne i) (bounded j), ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨z, ⟨u,hu,rfl⟩, hnear⟩ := exists_lt_of_csInf_lt
    (((hne 0).mono (hsub 0)).image cost) (show sInf (cost '' all) < minMax cost all + ε/2 by
      unfold minMax; linarith)
  obtain ⟨R,v,hv,hv'⟩ := hcore u hu (ε/2) (half_pos hε)
  refine ⟨R, fun N hN => ?_⟩
  have hupp : minMax cost (ball N) ≤ cost v := csInf_le (bounded N) ⟨v, hnest hN hv, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lower N))]
  change cost u < minMax cost all + ε/2 at hnear
  linarith

/-- Passage of a uniform bounded-domain coefficient to a limit. The Weyl
factor may vary along the exhaustion, as it does with the domain volume. -/
theorem exhaustion_coefficient {eigenR WR : ℕ → ℝ} {lam W c : ℝ}
    (hl : Tendsto eigenR atTop (𝓝 lam)) (hw : Tendsto WR atTop (𝓝 W))
    (h : ∀ᶠ R in atTop, c * WR R ≤ eigenR R) : c * W ≤ lam :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hw) hl h

end Polya
