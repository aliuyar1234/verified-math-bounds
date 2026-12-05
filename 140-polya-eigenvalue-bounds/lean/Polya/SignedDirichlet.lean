import Polya.SignedDominance
import Polya.DirichletBound

noncomputable section
namespace Polya
open Set MeasureTheory Finset
open scoped ENNReal

theorem signed_dirichlet_budget {n k : ℕ} (hn : 2 ≤ n) (d : DirichletFourierData n k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G)
    {a t : ℝ} (ha : 1<a) (ht : 0 ≤ t) (htb : t < 2/(n:ℝ)) :
    (a-1)*d.normalizedMass ≤ novemberJ n a (2/n) t := by
  let b := 2/(n:ℝ)
  let Y := fun ξ : Frequency n => a*d.f ξ-‖ξ‖^2*d.f ξ-(b-t)*d.compressedEnergy ξ-t*d.flux ξ
  have npos : (0:ℝ)<n := by exact_mod_cast d.dimension_pos
  have bpos : 0<b := div_pos (by norm_num) npos
  have b1 : b≤1 := (div_le_one npos).mpr (by exact_mod_cast hn)
  have it := (d.energyMoment_integrable 0).const_mul a
  have ik := d.kineticMoment_integrable 0
  have ic := d.projectedInt.const_mul (b-t)
  have ip := d.currentInt.const_mul t
  have iy : Integrable Y := (((it.sub ik).sub ic).sub ip)
  have Yle (ξ : Frequency n) (hr : 0<‖ξ‖) (h1 : ‖ξ‖≠1) : Y ξ ≤ radialValue a b ‖ξ‖ t := by
    apply le_trans _ (signed_pointwise hr h1 (s.pointwise ξ))
    dsimp [Y]
    linear_combination mul_le_mul_of_nonneg_left (d.projected_current_variance ξ) (sub_nonneg.mpr htb.le) +
      t * d.f_current ξ
  have hineq := signed_frequency_integral d.dimension_pos ha.le bpos.le
    (by simpa [abs_of_nonneg ht] using htb.le.trans b1) Y iy Yle
  have eq : (∫ ξ, Y ξ) = a*(d.κ*k) - d.κ*d.coords.m id -
      b*(d.κ*d.coords.K (fun _ _ => 1)) := by
    dsimp only [Y]
    erw [integral_sub ((it.sub ik).sub ic) ip,integral_sub (it.sub ik) ic,integral_sub it ik]
    simp only [integral_const_mul,DirichletFourierData.f,d.energyMoment_integral,d.kineticMoment_integral,
      show (∫ ξ, d.flux ξ) = ∫ ξ, d.compressedEnergy ξ from d.trace_current_link,
      d.projected_total,pow_zero,pow_one,Nat.zero_add]
    have h : d.coords.m (fun _ => 1) = k := by simp [Coordinates.m]
    rw [h]
    rw [show (d.coords.m id) = d.coords.m (fun x => x) from rfl]
    ring
  have gap := d.coords.two_trB_le
  have g : d.coords.m (fun x => 1-x) = (k:ℝ)-d.coords.m id := by
    simp [Coordinates.m,Finset.sum_sub_distrib]
  rw [g,d.dimension_eq] at gap
  have gb : b*d.coords.K (fun _ _ => 1) ≤ (k:ℝ)-d.coords.m id := by
    rw [show b*d.coords.K (fun _ _ => 1) = 2*d.coords.K (fun _ _ => 1)/(n:ℝ) by dsimp [b]; ring,
      div_le_iff₀ npos]
    linarith
  have κpos : 0 < d.κ := by rw [d.normalization]; exact div_pos (by positivity) d.positive_volume
  have bud : (a-1)*(d.κ*k) ≤ ∫ ξ, Y ξ := by
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left gb κpos.le]
  have ωpos : 0 < volume.real (Metric.ball (0 : Frequency n) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold DirichletFourierData.normalizedMass
  rw [mul_div_assoc',div_le_iff₀ ωpos]
  simpa [mul_comm] using bud.trans hineq

/-- Every admissible signed trial bounds the normalized eigenvalue. Taking
the supremum gives the all-dimensional coefficient for the input data. -/
theorem signed_dirichlet_coefficient {n k : ℕ} (hn : 2≤n) (d : DirichletFourierData n k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    bestSigned n ≤ ENNReal.ofReal (d.normalizedMass ^ (-(2:ℝ)/n)) := by
  apply iSup_le
  intro a
  apply iSup_le
  intro t
  apply ENNReal.ofReal_le_ofReal
  have h := signed_dirichlet_budget hn d s a.2 t.2.1 t.2.2.1
  have kp : 0<d.κ := by rw [d.normalization]; exact div_pos (by positivity) d.positive_volume
  have mp : 0<d.normalizedMass := div_pos (mul_pos kp (by exact_mod_cast d.index_pos))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
  have hh : ((a:ℝ)-1)/novemberJ n a (2/n) t ≤ d.normalizedMass⁻¹ := by
    rw [div_le_iff₀ t.2.2.2,← div_eq_inv_mul,le_div_iff₀ mp]
    exact h
  have e : -(2:ℝ)/n = -(2/(n:ℝ)) := neg_div ..
  rw [e,Real.rpow_neg mp.le,← Real.inv_rpow mp.le]
  apply Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr a.2.le) t.2.2.2.le) hh
  positivity

theorem dirichlet_strict_improvement {n k : ℕ} (hn : 2≤n) (d : DirichletFourierData n k)
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (s : EigenfunctionRealization d G) :
    bestNovember n < ENNReal.ofReal (d.normalizedMass ^ (-(2:ℝ)/n)) :=
  (universal_strict_improvement hn).trans_le (signed_dirichlet_coefficient hn d s)

end Polya

