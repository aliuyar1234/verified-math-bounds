import Polya.DirichletResults
import Polya.VolumeExhaustion

noncomputable section
namespace Polya
open MeasureTheory Set Filter Topology

/-- Weyl eigenvalue scale at index k for a domain of volume V. -/
def weylScale (n k : ℕ) (V : ℝ) :=
  (((2*Real.pi)^n*(k:ℝ))/(volume.real (Metric.ball (0 : Frequency n) 1)*V))^((2:ℝ)/n)

theorem undo_spectral_dilation {n k : ℕ} (d : DirichletFourierData n k) {V eigen c : ℝ}
    (hV : 0<V) (he : 0<eigen) (dilation : volume.real d.domain=eigen^((n:ℝ)/2)*V)
    (bound : c ≤ d.normalizedMass ^ (-(2:ℝ)/n)) :
    c * weylScale n k V ≤ eigen := by
  let ω := volume.real (Metric.ball (0 : Frequency n) 1)
  let W := (2*Real.pi)^n*(k:ℝ)/(ω*V)
  have hw : 0<ω := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have npos : (0:ℝ)<n := by exact_mod_cast d.dimension_pos
  have kpos : (0:ℝ)<k := by exact_mod_cast d.index_pos
  have wpos : 0<W := div_pos (mul_pos (pow_pos (mul_pos (by norm_num) Real.pi_pos) _) kpos) (mul_pos hw hV)
  have epos := Real.rpow_pos_of_pos he ((n:ℝ)/2)
  have id : d.normalizedMass = W/eigen^((n:ℝ)/2) := by
    unfold DirichletFourierData.normalizedMass W
    rw [d.normalization,dilation]
    change _ / ω = _
    field_simp
  have eq : d.normalizedMass ^ (-(2:ℝ)/n) = eigen / W^((2:ℝ)/n) := by
    rw [id,neg_div,Real.rpow_neg_eq_inv_rpow,inv_div,Real.div_rpow epos.le wpos.le,
      ← Real.rpow_mul he.le,show ((n:ℝ)/2)*(2/(n:ℝ))=1 by field_simp]
    rw [Real.rpow_one]
  rw [eq] at bound
  exact (le_div_iff₀ (Real.rpow_pos_of_pos wpos _)).mp bound

theorem weyl_exhaustion {n k : ℕ} (μ : Measure (Frequency n)) (Ω : Set (Frequency n))
    (hf : μ Ω ≠ ⊤) (hv : 0<μ.real Ω) {lam : ℕ → ℝ} {e c : ℝ}
    (he : Tendsto lam atTop (𝓝 e))
    (bounded : ∀ᶠ (R : ℕ) in atTop,
      c*weylScale n k (μ.real (Ω ∩ Metric.ball 0 (R:ℝ))) ≤ lam R) :
    c*weylScale n k (μ.real Ω) ≤ e := by
  have hw : 0<volume.real (Metric.ball (0 : Frequency n) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h := volume_exhaustion μ Ω 0 hf
  have continuity : Tendsto (fun R : ℕ => weylScale n k (μ.real (Ω ∩ Metric.ball 0 (R:ℝ)))) atTop
      (𝓝 (weylScale n k (μ.real Ω))) := by
    unfold weylScale
    by_cases hk : k=0
    · simp [hk]
    · have hpos : 0 < (2*Real.pi)^n*(k:ℝ)/(volume.real (Metric.ball (0 : Frequency n) 1)*μ.real Ω) :=
        div_pos (mul_pos (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hk)) (mul_pos hw hv)
      exact (tendsto_const_nhds.div (tendsto_const_nhds.mul h) (mul_pos hw hv).ne').rpow_const (Or.inl hpos.ne')
  exact exhaustion_coefficient he continuity bounded

end Polya

