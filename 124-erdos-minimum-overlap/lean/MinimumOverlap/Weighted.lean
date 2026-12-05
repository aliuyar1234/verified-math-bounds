import MinimumOverlap.Binding
import MinimumOverlap.Profile

open MeasureTheory
namespace MinimumOverlap.Certificate.Binding
open MinimumOverlap.Certificate.Dual

private theorem retained_tent {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (d : ℝ) (j : ℕ) (hj : 0 < j) (hJ : j ≤ 18) :
    ∑ i : Fin 456, (tentWeight j i:ℝ)*smoothLag D d i = 576*smoothLag D (24*d) j := by
  have H := smooth_tent D hm hb 24 (by decide) d (j:ℝ)
  norm_num only [Nat.cast_ofNat,Nat.reducePow,Nat.reduceMul,Nat.reduceSub] at H
  rw [H,Fin.sum_univ_eq_sum_range (fun i => (tentWeight j i:ℝ)*smoothLag D d i)]
  let a := 24*j-23
  have ha : a+47 ≤ 456 := by dsimp [a]; omega
  let F (i : ℕ) := (tentWeight j i:ℝ)*smoothLag D d i
  have he : ∑ i ∈ Finset.range 456, F i = ∑ i ∈ Finset.Ico a (a+47), F i := by
    symm; apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i hi hn; simp only [Finset.mem_Ico] at hn
      have hz : tentWeight j i=0 := by unfold tentWeight; dsimp [a] at hn; omega
      simp [F,hz]
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl; intro k hk; simp only [Finset.mem_range] at hk
  have hwt : tentWeight j (a+k) = min (k+1) (47-k) := by dsimp [tentWeight,a]; omega
  have idx : ((a+k:ℕ):ℝ) = 24*(j:ℝ) + k + 1-24 := by
    dsimp [a]; rw [Nat.cast_add,Nat.cast_sub (by omega)]; push_cast; ring
  simp [F,hwt,idx]

private theorem center_sum (x : ℕ → ℝ) : ∑ i : Fin 456, (foldedWeight i:ℝ)*x i = centerValue x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (foldedWeight i:ℝ)*x i),centerValue,Fin.sum_univ_eq_sum_range (fun i => (centerWeight i:ℝ)*x i)]
  symm; change (∑ i ∈ Finset.range 24, (foldedWeight i:ℝ)*x i) = _
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by decide))
  intro i _ h; simp only [Finset.mem_range] at h
  have hz : foldedWeight i=0 := by unfold foldedWeight; split <;> omega
  simp [hz]

private theorem initial_physical {D : ℝ → ℝ} (hD : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (he : ∀ t, D (-t) = D t) (d : ℝ) :
    (∑ i : Fin 456, (initial i:ℝ)*smoothLag D d i)/576 =
      ((mu[500]?.getD 0:ℤ)-250*theta:ℝ)*smoothLag D (24*d) 0 +
      ∑ j ∈ Finset.range 18, 2*(commonWeight (j+1):ℝ)*smoothLag D (24*d) (j+1) := by
  simp only [initial,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,add_mul,
    Finset.sum_add_distrib,Finset.sum_mul,mul_assoc,← Finset.mul_sum]
  have H0 := center_sum (fun i => smoothLag D d i)
  rw [H0,center_smooth hD hb he,Finset.sum_comm (s := Finset.univ) (t := Finset.range 18)]
  simp_rw [← Finset.mul_sum]
  have inner (j : ℕ) (hj : j ∈ Finset.range 18) := retained_tent hD hb d (j+1) (by omega) (by simpa using hj)
  have H : ∀ j ∈ Finset.range 18, ∑ i : Fin 456, (tentWeight (j+1) i:ℝ)*smoothLag D d i = 576*smoothLag D (24*d) (j+1) := by
    intro j hj; simpa using inner j hj
  have E : (∑ j ∈ Finset.range 18, (commonWeight (j+1):ℝ)*(∑ i : Fin 456, (tentWeight (j+1) i:ℝ)*smoothLag D d i)) =
      576*∑ j ∈ Finset.range 18, (commonWeight (j+1):ℝ)*smoothLag D (24*d) (j+1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; rw [H j hj]; ring
  rw [E]; ring

/-- The normalized price of the retained source lags, including the fixed cap cost. -/
noncomputable def retainedPrice (D : ℝ → ℝ) (d t : ℝ) :=
  t*(priceTwice:ℝ)/(2*denominator) + (((mu[500]?.getD 0:ℤ)-250*theta:ℝ)*smoothLag D (24*d) 0 +
    ∑ j ∈ Finset.range 18, 2*(commonWeight (j+1):ℝ)*smoothLag D (24*d) (j+1))/denominator

theorem physical_price {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : (∫ x, f x)=1) {t d : ℝ} (ht : 0<t) (hd : 0≤d)
    (hmax : ∀ z, correlation f z ≤ t) (r : Strip) (hr : r ∈ Certificate.R2.central)
    (hl : (r.lo:ℝ) ≤ smoothLag (evenLag f) (24*d) 0/t) (hu : smoothLag (evenLag f) (24*d) 0/t ≤ r.hi) :
    retainedPrice (evenLag f) d t ≤ t*r.bound := by
  obtain ⟨hD,hK,_⟩ := evenLag_properties hf hs hb hm
  have he (z : ℝ) : evenLag f (-z) = evenLag f z := by simp [evenLag,add_comm]
  let x := normalizedLag f d t
  have h0 : centerValue x/576 = smoothLag (evenLag f) (24*d) 0/t := by
    have H := center_smooth hD hK he d
    unfold centerValue at H ⊢; dsimp [x,normalizedLag]; simp_rw [← mul_div_assoc,← Finset.sum_div,H]; ring
  have H := source_price r hr x (physical_domain hf hs hb hm hd ht hmax) (h0 ▸ hl) (h0 ▸ hu)
  have V := initial_physical hD hK he d
  dsimp only [x,normalizedLag] at H
  simp_rw [← mul_div_assoc,← Finset.sum_div] at H
  have h := mul_le_mul_of_nonneg_left H ht.le
  unfold retainedPrice
  convert h using 1
  rw [← V]; field_simp [ht.ne',show (denominator:ℝ) ≠ 0 by exact_mod_cast signs.1.ne']

end MinimumOverlap.Certificate.Binding
