import Polya.SignedDirichlet
import Polya.FiniteDomain

noncomputable section
namespace Polya
open Set Filter MeasureTheory
open scoped ENNReal

/-- There is one real coefficient strictly better than November shared
by all normalized bounded Dirichlet realizations in this dimension. -/
theorem uniform_signed_improvement {n : ℕ} (hn : 2≤n) :
    ∃ c : ℝ, bestNovember n < ENNReal.ofReal c ∧
      ∀ (k : ℕ) (d : DirichletFourierData n k) {G : Type*} [NormedAddCommGroup G]
        [InnerProductSpace ℂ G], EigenfunctionRealization d G →
          c ≤ d.normalizedMass ^ (-(2:ℝ)/n) := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_between (universal_strict_improvement hn)
  have ht : q≠⊤ := (hq₂.trans_le le_top).ne
  refine ⟨q.toReal,by rwa [ENNReal.ofReal_toReal ht],?_⟩
  intro k d G instG instI s
  have h := hq₂.le.trans (signed_dirichlet_coefficient hn d s)
  have kk : 0<d.κ := by rw [d.normalization]; exact div_pos (by positivity) d.positive_volume
  have mp : 0<d.normalizedMass := div_pos (mul_pos kk (by exact_mod_cast d.index_pos))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
  simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg mp.le _)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)

/-- The same improved uniform coefficient transfers to arbitrary
finite-measure domains with the usual spectral and form-core hypotheses. -/
theorem finite_measure_strict_improvement {n : ℕ} (hn : 2≤n) :
    ∃ c : ℝ, bestNovember n < ENNReal.ofReal c ∧
      ∀ (k : ℕ) (Ω : Set (Frequency n)) (_ : volume Ω≠⊤) (_ : 0<volume.real Ω)
        (T : Type*) (cost : T → ℝ) (all : Set T) (ball : ℕ → Set T)
        (_ : ∀ R, ball R ⊆ all) (_ : Monotone ball) (_ : ∀ᶠ R in atTop, (ball R).Nonempty)
        (_ : BddBelow (cost '' all))
        (_ : ∀ u ∈ all, ∀ ε : ℝ, 0<ε → ∃ R v, v ∈ ball R ∧ cost v<cost u+ε)
        {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G],
        (∀ᶠ (R : ℕ) in atTop, Nonempty (BoundedRealization n k
          (volume.real (Ω ∩ Metric.ball 0 (R:ℝ))) (minMax cost (ball R)) G)) →
        c*weylScale n k (volume.real Ω) ≤ minMax cost all := by
  obtain ⟨c,hc,uniform⟩ := uniform_signed_improvement hn
  refine ⟨c,hc,?_⟩
  intro k Ω hf hv T cost all ball sub nested ne lb core G instG instI realiz
  exact finite_domain_bound Ω hf hv T cost all ball sub nested ne lb core realiz (fun d s=>uniform k d s)

end Polya

