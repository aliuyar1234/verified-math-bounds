import Grothendieck.LeadingGain
import Grothendieck.HelperTail
import Grothendieck.HarmonicTail

open Finset
namespace Grothendieck.Harmonic

def Row.count : Row → ℕ
  | .helper _ => 360
  | .angular p _ _ _ => if p=3/40 then 173 else 610

noncomputable def Row.tailBudget : Row → ℝ
  | .helper cs => 1-∑ k∈range 360, Pure.composed (helperReal cs true) (2*k+1)
  | .angular p _ _ _ => if p=3/40 then 86/100000000 else 856/100000000

noncomputable def Row.odd (r : Row) (k : ℕ) := taylorCoefficient r.continuation (2*k+1)

private def Row.Upper (r : Row) : Prop :=
  Summable (fun k : ℕ => ‖r.odd (k+r.count)‖) ∧ (∑' k : ℕ, ‖r.odd (k+r.count)‖)≤r.tailBudget

private theorem helper_upper (cs : Array ℚ) (hc : (Row.helper cs).Valid) : (Row.helper cs).Upper :=
  ⟨helper_odd_summable cs hc _,helper_odd_tail cs hc _⟩

private theorem strong_upper (s : Array ℤ) : (Row.angular (114/125) (3/250) false s).Upper := by
  have he : (Row.angular (114/125) (3/250) false s).continuation =
    Covariance.continuation (binnedRule s) (114/125) (3/250) false := by
    funext z
    simp [Row.continuation,Witness.cellCov,Witness.signed,Covariance.continuation,
      Covariance.signedCov,Covariance.cov]
  simp only [Row.Upper,Row.odd,he,Row.count,Row.tailBudget,ite_eq_right (by norm_num : ¬(114/125:ℚ)=3/40)]
  exact ⟨Covariance.strong_summable (binnedRule_measurable _) (binnedRule_norm _),
    Covariance.strong_tail (binnedRule_measurable _) (binnedRule_norm _)⟩

private theorem mild_upper (s : Array ℤ) : (Row.angular (3/40) (1/40) true s).Upper := by
  have he : (Row.angular (3/40) (1/40) true s).continuation =
    Covariance.continuation (binnedRule s) (3/40) (1/40) true := by
    funext z
    simp [Row.continuation,Witness.cellCov,Witness.signed,Covariance.continuation,
      Covariance.signedCov,Covariance.cov]
  simp only [Row.Upper,Row.odd,he,Row.count,Row.tailBudget,ite_true]
  exact ⟨Covariance.mild_summable (binnedRule_measurable _) (binnedRule_norm _),
    Covariance.mild_tail (binnedRule_measurable _) (binnedRule_norm _)⟩

private theorem rows_upper (i : Fin 17) : (rows i).Upper := by
  have hv := rows_valid i
  fin_cases i
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact helper_upper _ hv
  · exact strong_upper _
  · exact strong_upper _
  · exact mild_upper _
  · exact strong_upper _
  · exact strong_upper _

private noncomputable def Row.remainder (r : Row) (n : ℕ) := if n<r.count then 0 else ‖r.odd n‖

private theorem remainder_bound (r : Row) (h : r.Upper) :
    Summable r.remainder ∧ (∑' k : ℕ, r.remainder k)≤r.tailBudget := by
  have hh : HasSum r.remainder (∑' k : ℕ, ‖r.odd (k+r.count)‖) := by
    apply (hasSum_nat_add_iff' r.count).mp
    have hz : ∑ k∈range r.count, r.remainder k=0 := sum_eq_zero fun k hk => by
      simp [Row.remainder,mem_range.mp hk]
    rw [hz,sub_zero]
    simpa [Row.remainder] using h.1.hasSum
  exact ⟨hh.summable,hh.tsum_eq ▸ h.2⟩

noncomputable def prefixAt (k : ℕ) := ∑ i : Fin 17, (weight i:ℂ)*
  (if k<(rows i).count then (rows i).odd k else 0)

noncomputable def finiteDebt : ℝ :=
  (∑ k∈range 609, ‖prefixAt (k+1)‖) + ∑ i : Fin 17, (weight i:ℝ)*(rows i).tailBudget

private theorem count_le (r : Row) : r.count≤610 := by
  cases r with
  | helper => exact (by decide : 360≤610)
  | angular p q n s => by_cases hp : p=3/40 <;> simp [Row.count,hp]

private theorem point_bound (k : ℕ) :
    ‖taylorCoefficient continuation (2*k+1)‖ ≤ ‖prefixAt k‖+∑ i : Fin 17, (weight i:ℝ)*(rows i).remainder k := by
  let e (i : Fin 17) := (weight i:ℂ)*(if k<(rows i).count then 0 else (rows i).odd k)
  have he : taylorCoefficient continuation (2*k+1) = prefixAt k+∑ i, e i := by
    rw [mixture_taylor,prefixAt,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : k<(rows i).count <;> simp [e,h,Row.odd]
  rw [he]
  apply (norm_add_le ..).trans
  apply add_le_add le_rfl
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  have hw : 0≤(weight i:ℝ) := by exact_mod_cast nonneg_weight i
  simp only [e,norm_mul,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg hw,Row.remainder]
  split <;> simp

private theorem prefix_hasSum :
    HasSum (fun k : ℕ => ‖prefixAt (k+1)‖) (∑ k∈range 609, ‖prefixAt (k+1)‖) := by
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hh (i : Fin 17) : ¬(k+1<(rows i).count) := by have := count_le (rows i); simp at hk; omega
  simp [prefixAt,hh]

theorem contracted_tail_le_finiteDebt : (∑' k : ℕ, ‖rounding.contractedCoefficient (k+1)‖)≤finiteDebt := by
  let rem (i : Fin 17) (k : ℕ) := (weight i:ℝ)*(rows i).remainder k
  have hrem (i : Fin 17) : Summable (rem i) := (remainder_bound (rows i) (rows_upper i)).1.mul_left _
  have hrem1 (i : Fin 17) : Summable (fun k : ℕ => rem i (k+1)) :=
    (summable_nat_add_iff (f:=rem i) 1).2 (hrem i)
  have hs := prefix_hasSum.summable.add (summable_sum (s:=univ) (fun i _ => hrem1 i))
  have hd : Summable (fun k => ‖rounding.contractedCoefficient (k+1)‖) :=
    (summable_nat_add_iff (f:=fun k => ‖rounding.contractedCoefficient k‖) 1).2 rounding.contractedCoefficient_summable
  have hpt (k : ℕ) : ‖rounding.contractedCoefficient (k+1)‖≤‖prefixAt (k+1)‖+∑ i, rem i (k+1) := by
    apply le_trans _ (point_bound (k+1))
    change ‖taylorCoefficient continuation _*(AnalyticRounding.contraction:ℂ)^_‖≤_
    rw [norm_mul,norm_pow]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply pow_le_one₀ (norm_nonneg _)
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    norm_num [AnalyticRounding.contraction]
  have h := hd.tsum_le_tsum hpt hs
  rw [Summable.tsum_add prefix_hasSum.summable (summable_sum (fun i _ => hrem1 i)),prefix_hasSum.tsum_eq,
    Summable.tsum_finsetSum (fun i _ => hrem1 i)] at h
  unfold finiteDebt
  apply h.trans (add_le_add le_rfl _)
  apply sum_le_sum
  intro i _
  have hpos : 0≤(weight i:ℝ) := by exact_mod_cast nonneg_weight i
  have h0 (k : ℕ) : 0≤rem i k := mul_nonneg hpos (by unfold Row.remainder; split <;> simp)
  have hu := tsum_comp_le_tsum_of_inj (hrem i) h0 (i:=fun k : ℕ => k+1) (fun _ _ h => Nat.add_right_cancel h)
  apply hu.trans
  rw [show (∑' k, rem i k)=(weight i:ℝ)*∑' k, (rows i).remainder k from tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (remainder_bound (rows i) (rows_upper i)).2 hpos

theorem comparison_of_finite_debt
    (h : finiteDebt≤(999999/1000000:ℝ)*(7119744349/10000000000)-100000/140457) :
    IsGrothendieckBound (candidate:ℝ) ∧ complexGrothendieckConstant≤candidate ∧
      complexGrothendieckConstant<haagerupGamma⁻¹ := by
  apply comparison_of_contracted_gain
  have hz : (7119744349/10000000000:ℝ)≤‖taylorCoefficient continuation 1‖ :=
    Leading.mixture_leading.1.trans (Complex.re_le_norm _)
  have he : ‖rounding.contractedCoefficient 0‖=‖taylorCoefficient continuation 1‖*(999999/1000000) := by
    change ‖taylorCoefficient continuation (2*0+1)*(AnalyticRounding.contraction:ℂ)^(2*0+1)‖=_
    rw [norm_mul,norm_pow,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    norm_num [AnalyticRounding.contraction]
  have ht := contracted_tail_le_finiteDebt
  unfold AnalyticRounding.contractedGain
  rw [he]
  norm_num [candidate]
  linarith

end Grothendieck.Harmonic
