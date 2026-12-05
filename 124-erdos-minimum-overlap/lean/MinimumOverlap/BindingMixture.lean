import MinimumOverlap.Weighted
import MinimumOverlap.WeightedGrid

namespace MinimumOverlap.Certificate.Binding
open MeasureTheory
noncomputable section
set_option maxRecDepth 8192

private theorem split_lags (n : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2*n+1), F i = F n + ∑ j ∈ Finset.range n, (F (n-(j+1))+F (n+(j+1))) := by
  rw [show 2*n+1 = n+(n+1) by omega,Finset.sum_range_add,Finset.sum_range_succ' (fun k => F (n+k)),Nat.add_zero,Finset.sum_add_distrib]
  have H := Finset.sum_range_reflect F n
  have E : (∑ j ∈ Finset.range n, F (n-(j+1))) = ∑ j ∈ Finset.range n, F (n-1-j) :=
    Finset.sum_congr rfl fun _ _ => congrArg F (by omega)
  rw [E,H]; ring

private theorem priced (a s U : ℝ) (hl : 0 ≤ s) (hu : s ≤ U) : a*s ≤ max 0 a*U := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha]; exact mul_le_mul_of_nonneg_left hu ha
  · rw [max_eq_left ha,zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg ha hl

def mixture (f : ℝ → ℝ) := lagMixture 500 (fun i => (mu[i]?.getD 0:ℝ)/denominator) f (1/250)

def centerLag (f : ℝ → ℝ) := smoothLag (evenLag f) (1/250) 0

/-- The signed weighted overlap pays for the common retained coefficients and
the fixed cap cost, with half caps at the two extreme lags. -/
theorem mixture_upper {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {t : ℝ} (hmax : ∀ z, correlation f z ≤ t) :
    mixture f - 250*(theta:ℝ)/denominator * centerLag f ≤ retainedPrice (evenLag f) (1/6000) t := by
  let d : ℝ := 1/250
  let S := smoothLag (correlation f) d
  let E := smoothLag (evenLag f) d
  have caps := smoothed_caps hf hs hb hmax (n := 500) (d := d) (by norm_num [d]) (by norm_num [d])
  have avg (j : ℝ) : 2*E j = S (-j)+S j := by dsimp only [E,S]; rw [smooth_even_profile hf hb hmax]; ring
  have zero : E 0 = S 0 := by have H := avg 0; rw [neg_zero] at H; linarith
  let w (i : ℕ) : ℤ := mu[i]?.getD 0
  let c (j : ℕ) : ℤ := if j ≤ 18 then commonWeight j else 0
  let a (j : ℕ) : ℤ := (if j=500 then 1 else 2) * (max 0 (w (500-j)-c j)+max 0 (w (500+j)-c j))
  let U (j : ℕ) := if j=500 then t/2 else t
  have row (j : ℕ) : (w (500-j):ℝ)*S (-(j:ℝ))+(w (500+j):ℝ)*S j ≤
      t/2*(a j:ℝ) + 2*(c j:ℝ)*E j := by
    have H (s : ℝ) (hs' : s=(j:ℝ) ∨ s= - (j:ℝ)) : S s ≤ U j := by
      by_cases h : j=500
      · subst j; rcases hs' with rfl | rfl <;> first | exact caps.2.1 | exact caps.2.2
      · simpa [U,h,S] using (caps.1 s).2
    have m := priced ((w (500-j):ℝ)-c j) (S (- (j:ℝ))) (U j) (caps.1 _).1 (H _ (Or.inr rfl))
    have p := priced ((w (500+j):ℝ)-c j) (S j) (U j) (caps.1 _).1 (H _ (Or.inl rfl))
    calc
      _ = (((w (500-j):ℝ)-c j)*S (-(j:ℝ)) + ((w (500+j):ℝ)-c j)*S j) + (c j:ℝ)*(S (-j)+S j) := by ring
      _ ≤ _ := add_le_add (add_le_add m p) le_rfl
      _ = _ := by
        rw [← avg]
        dsimp only [a]; push_cast
        by_cases h : j=500 <;> simp only [U,h,ite_true,ite_false] <;> ring
  have sumrow := Finset.sum_le_sum (s := Finset.range 500) (fun j _ => row (j+1))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sumrow
  have C : (∑ j ∈ Finset.range 500, (a (j+1):ℝ)) = priceTwice := by push_cast [priceTwice,a,w,c]; rfl
  have R : (∑ j ∈ Finset.range 500, (c (j+1):ℝ)*E (j+1)) = ∑ j ∈ Finset.range 18, (commonWeight (j+1):ℝ)*E (j+1) := by
    have h : (∑ j ∈ Finset.range 500, (c (j+1):ℝ)*E (j+1)) = ∑ j ∈ Finset.range 18, (c (j+1):ℝ)*E (j+1) := by
      symm; apply Finset.sum_subset (Finset.range_subset_range.mpr (by decide))
      intro j _ hj; simp only [Finset.mem_range] at hj; simp [c,show ¬ j+1 ≤ 18 by omega]
    rw [h]; apply Finset.sum_congr rfl; intro j hj; have h' : j+1 ≤ 18 := Finset.mem_range.mp hj; simp [c,h']
  push_cast at sumrow
  simp_rw [mul_assoc,← Finset.mul_sum] at sumrow
  rw [C,R] at sumrow
  have mix : mixture f * denominator = (w 500:ℝ)*S 0 +
      ∑ j ∈ Finset.range 500, ((w (500-(j+1)):ℝ)*S (-(j+1 : ℝ))+(w (500+(j+1)):ℝ)*S (j+1)) := by
    unfold mixture lagMixture
    rw [Finset.sum_mul]; have H (i : ℕ) : (mu[i]?.getD 0:ℝ)/denominator * smoothLag (correlation f) (1/250) (i-(500:ℕ)) * denominator = (w i:ℝ)*S (i-500) := by
      dsimp [w,S,d]; field_simp [show (denominator:ℝ) ≠ 0 by exact_mod_cast signs.1.ne']
    simp_rw [H]; rw [split_lags 500]; norm_num only [Nat.cast_ofNat,sub_self]; congr 1
    apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
    rw [Nat.cast_sub (show j+1 ≤ 500 by omega),Nat.cast_add,Nat.cast_add]; push_cast; ring_nf
  have hp : (0:ℝ) < denominator := by exact_mod_cast signs.1
  unfold retainedPrice
  norm_num only [show (24:ℝ)*(1/6000) = d by norm_num [d]]
  change mixture f - _ * E 0 ≤ t*priceTwice/(2*denominator) + (((w 500:ℝ)-250*theta)*E 0 + ∑ j ∈ Finset.range 18, 2*(commonWeight (j+1):ℝ)*E (j+1))/denominator
  simp_rw [mul_assoc,← Finset.mul_sum,zero]
  rw [Finset.sum_add_distrib] at mix
  have subidx (k : ℕ) : 500-(k+1) = 499-k := by omega
  simp_rw [subidx] at mix
  field_simp [hp.ne']; linarith only [mix,sumrow]

end
end MinimumOverlap.Certificate.Binding
