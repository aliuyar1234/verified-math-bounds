import MinimumOverlap.BindingNormalization

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Source0
open Forms
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem actual_mixture (f : ℝ → ℝ) :
    (16/(1/250:ℝ))*lagMixture model.n model.weights f (1/250) = 4*denominator*Binding.mixture f := by
  change _ = 4*denominator*lagMixture 500 _ f (1/250)
  unfold lagMixture
  rw [Finset.mul_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
  have H := List.all_eq_true.mp lag_scale k (List.mem_range.mpr (Finset.mem_range.mp hk))
  simp only [beq_iff_eq] at H
  have hd : (Binding.denominator:ℝ) ≠ 0 := by exact_mod_cast (show Binding.denominator ≠ 0 by decide +kernel)
  have he : (model.lag[k]?.getD 0:ℝ)*(1000*Binding.denominator) = denominator*(Binding.mu[k]?.getD 0:ℝ) := by exact_mod_cast H
  change 16/(1/250:ℝ)*((model.lag[k]?.getD 0:ℝ)*_) = 4*denominator*(((Binding.mu[k]?.getD 0:ℝ)/Binding.denominator)*_)
  field_simp [hd]
  simp only [show model.n=500 by rfl,Nat.cast_ofNat]
  nlinarith only [congrArg (fun x : ℝ => x*smoothLag (correlation f) (1/250) ((k:ℝ)-500)) he]

theorem binding_bound (ps : ∀ x : ℕ → ℝ, 0 ≤ value model.remainder x)
    {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1)
    (hl : (lo:ℝ)≤firstMoment f) (hr : firstMoment f≤hi) (M : ℝ) (cap : ∀ z, correlation f z≤M) :
    (380635951724713:ℝ)/10^15 ≤ M := by
  by_contra! hM
  have htarget : Binding.target=(380635951724713:ℝ)/10^15 := by norm_num [Binding.target,Binding.C,R2.constants]
  have peak (z : ℝ) : correlation f z ≤ Binding.target := htarget ▸ (cap z).trans hM.le
  have gap := Binding.central_gap hf hs hb hm peak
  have hn : 0<model.n := by decide +kernel
  have hd : (0:ℝ)<1/250 := by norm_num
  have size : (model.n:ℝ)*(1/250)=2 := by change (500:ℝ)*(1/250)=2; norm_num
  have bound := model_expectation model hn hd size hf hs hb hm ps
  have diag := diagonal_threshold model q hn hd size hf hs hb hm
  obtain ⟨dw,a0,aEq,energy,trace,left,right⟩ := binding_numbers
  have Dp : (0:ℝ)<denominator := by exact_mod_cast dw
  have sn : (0:ℝ)≤A := by exact_mod_cast a0
  have ae : (A:ℝ)=denominator*(C.alpha:ℝ) := by exact_mod_cast aEq
  have en : (model.energy:ℝ)=(A:ℝ)*C.bessel := by exact_mod_cast energy
  have tr : (model.trace:ℝ)=4*denominator*(C.spin:ℝ) := by exact_mod_cast trace
  have ep (v : ℚ) (p : 4*denominator*C.base ≤ E v) :
      4*denominator*(C.base:ℝ) ≤ ((K:ℝ)-(A:ℝ)*C.varianceCap-4*(model.penalty q:ℝ))-(A:ℝ)*(v:ℝ)^2+B*v := by
    have H : ((4*denominator*C.base:ℚ):ℝ)≤((E v:ℚ):ℝ) := by exact_mod_cast p
    unfold E at H; push_cast at H; linarith only [H]
  have ph := endpoint_lower (A:ℝ) B _ (lo:ℝ) (firstMoment f) hi _ sn hl hr (ep lo left) (ep hi right)
  have s0 : smoothLag (correlation f) (1/250) 0 = Binding.centerLag f := by
    rw [Binding.centerLag,smooth_even_profile hf hb peak,neg_zero]; ring
  have aReal : (model.square:ℝ)*500^4 = (A:ℝ) := by unfold A; push_cast; rfl
  have bReal : (model.linear:ℝ)*500^2 = (B:ℝ) := by unfold B; push_cast; rfl
  have kReal : (model.phase0:ℝ)+model.phase2/12=(K:ℝ) := by unfold K; push_cast; rfl
  have qReal : (q:ℝ) = (denominator:ℝ)*(Binding.theta:ℝ)/(4*Binding.denominator) := by unfold q; push_cast; rfl
  rw [actual_mixture] at bound
  change (model.phase0:ℝ)+model.phase2/12+4*(∫ u,model.diagSlack f (1/250) u ∂phaseMeasure)+
    model.trace*(500-1/3-2*500*smoothLag (correlation f) (1/250) 0)-(model.square:ℝ)*500^4*
    (variance (gridMoment 500 (1/250) f) phaseMeasure+(firstMoment f)^2)+(model.linear:ℝ)*500^2*firstMoment f-
    model.energy*(∫ u,wrappedEnergy f 500 (1/250) u ∂phaseMeasure) ≤ _ at bound
  rw [s0,aReal,bReal,kReal,tr,en] at bound
  change 2*500*(q:ℝ)*smoothLag (correlation f) (1/250) 0 - (model.penalty q:ℝ) ≤ _ at diag
  rw [s0,qReal] at diag
  have scaled := mul_lt_mul_of_pos_left gap (show (0:ℝ)<4*denominator by positivity)
  unfold Binding.gain at scaled
  rw [ae] at bound ph
  simp only [div_eq_mul_inv,mul_inv_rev] at diag scaled
  nlinarith only [scaled,bound,ph,diag]

end
end MinimumOverlap.Certificate.Source0
