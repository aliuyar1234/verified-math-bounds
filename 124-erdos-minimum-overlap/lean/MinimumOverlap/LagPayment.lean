import MinimumOverlap.Threshold

open MeasureTheory ProbabilityTheory Set
namespace MinimumOverlap.Certificate.Forms
noncomputable section

abbrev Payments := List (ℕ × ℚ)

def priceAt (n : ℕ) (xs : Payments) (j : ℕ) : ℚ := (xs.map (fun p =>
  (if j=n+p.1 then p.2 else 0)+(if j=n-p.1 then p.2 else 0))).sum

def centerWeight (m : Model) : ℚ := min 0 ((m.lag[m.n]?.getD 0:ℤ):ℚ)

def adjusted (m : Model) (xs : Payments) (k : ℕ) : ℚ := ((m.lag[k]?.getD 0:ℤ):ℚ) -
  (if k=m.n then centerWeight m else 0) - priceAt m.n xs k

def edgeFactor (n k : ℕ) : ℚ := if k=0 ∨ k=2*n then 1/2 else 1

def priceCost (m : Model) (xs : Payments) : ℚ :=
  ((List.range (2*m.n+1)).map fun k => max 0 (adjusted m xs k)*edgeFactor m.n k).sum

def priceSlope (m : Model) (xs : Payments) : ℚ :=
  centerWeight m+(xs.map (fun p => 6*(p.1:ℚ)*p.2)).sum

private theorem payments_sum (n : ℕ) (xs : Payments) (P : ℕ → ℝ)
    (hi : ∀ a ∈ xs, a.1≤n) :
    (∑ k ∈ Finset.range (2*n+1), (priceAt n xs k:ℝ)*P k) =
    (xs.map (fun a => (a.2:ℝ)*(P (n+a.1)+P (n-a.1)))).sum := by
  induction xs with
  | nil => simp [priceAt]
  | cons a xs ih =>
    have H := ih (fun x hx => hi _ (List.mem_cons_of_mem _ hx))
    have ap : n+a.1<2*n+1 := by have := hi a List.mem_cons_self; omega
    have am : n-a.1<2*n+1 := by omega
    have split (k : ℕ) : (priceAt n (a::xs) k:ℝ)*P k =
        (if k=n+a.1 then a.2*P k else 0)+(if k=n-a.1 then a.2*P k else 0)+(priceAt n xs k:ℝ)*P k := by
      simp only [priceAt,List.map_cons,List.sum_cons,Rat.cast_add]; split_ifs <;> push_cast <;> ring
    simp_rw [split,Finset.sum_add_distrib]
    simp [H,Finset.mem_range,ap,am,mul_add]

/-- Price a signed mixture by its cap after removing matched positive lag
pairs. The removed mass pays the small-lag slope at the central overlap. -/
theorem lag_payment (m : Model) (xs : Payments) (valid : ∀ a ∈ xs, 0<a.1 ∧ a.1≤m.n ∧ 0≤a.2)
    {d : ℝ} (hd : 0<d) (hsize : (m.n:ℝ)*d=2) {f : ℝ → ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ Icc 0 2) (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1)
    {M : ℝ} (cap : ∀ t, correlation f t≤M) :
    lagMixture m.n m.weights f d ≤ (priceCost m xs:ℝ)*M + (priceSlope m xs:ℝ)*smoothLag (correlation f) d 0 := by
  let S := smoothLag (correlation f) d
  let P (k : ℕ) := S ((k:ℝ)-m.n)
  obtain ⟨hbnd,hp,hn⟩ := smoothed_caps hf hs hb cap hd hsize
  have capP (k : ℕ) : 0≤P k ∧ P k≤(edgeFactor m.n k:ℝ)*M := by
    refine ⟨(hbnd _).1,?_⟩
    unfold edgeFactor; split
    · rename_i h; rcases h with rfl|rfl
      · dsimp [P,S]; push_cast; simp only [zero_sub]; linarith only [hn]
      · dsimp [P,S]; push_cast; rw [show 2*(m.n:ℝ)-m.n=m.n by ring]; linarith only [hp]
    · simpa only [Rat.cast_one,one_mul] using (hbnd _).2
  have s0 : smoothLag (evenLag f) d 0 = S 0 := by
    rw [smooth_even_profile hf hb cap,neg_zero]; dsimp [S]; ring
  have V (a : ℕ × ℚ) (ha : a ∈ xs) :
      (a.2:ℝ)*(P (m.n+a.1)+P (m.n-a.1)) ≤ ((6*(a.1:ℚ)*a.2:ℚ):ℝ)*S 0 := by
    obtain ⟨hpos,hlim,hpay⟩ := valid a ha
    have small := profile_small_lag hf hs hb hm hd.le hpos
    rw [s0,smooth_even_profile hf hb cap] at small
    have pair : P (m.n+a.1)+P (m.n-a.1) = S a.1+S (-(a.1:ℝ)) := by dsimp [P]; push_cast [hlim]; congr 2 <;> ring
    rw [pair]; push_cast
    have pay : 0≤(a.2:ℝ) := by exact_mod_cast hpay
    nlinarith only [mul_le_mul_of_nonneg_left small pay]
  have mapSum (ys : Payments) (F G : (ℕ × ℚ) → ℝ) (H : ∀ a ∈ ys, F a ≤ G a) : (ys.map F).sum ≤ (ys.map G).sum := by
    induction ys with
    | nil => simp
    | cons a ys ih => exact add_le_add (H _ List.mem_cons_self) (ih (fun x hx => H x (List.mem_cons_of_mem _ hx)))
  have sumV := mapSum xs (fun a : ℕ × ℚ => (a.2:ℝ)*(P (m.n+a.1)+P (m.n-a.1))) (fun a : ℕ × ℚ => ((6*(a.1:ℚ)*a.2:ℚ):ℝ)*S 0) V
  have paySum : (xs.map (fun a => ((6*(a.1:ℚ)*a.2:ℚ):ℝ)*S 0)).sum =
      (((xs.map (fun a => 6*(a.1:ℚ)*a.2)).sum:ℚ):ℝ)*S 0 := by
    rw [Rat.cast_list_sum,List.map_map,List.sum_map_mul_right]; rfl
  rw [paySum] at sumV
  have rem (k : ℕ) : (adjusted m xs k:ℝ)*P k ≤ ((max 0 (adjusted m xs k)*edgeFactor m.n k:ℚ):ℝ)*M := by
    push_cast; obtain ⟨p0,pU⟩ := capP k
    rcases le_total 0 (adjusted m xs k:ℝ) with h|h
    · rw [max_eq_right h,mul_assoc]; exact mul_le_mul_of_nonneg_left pU h
    · rw [max_eq_left h,zero_mul,zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg h p0
  have each (k : ℕ) : m.weights k*P k = (adjusted m xs k:ℝ)*P k +
      (if k=m.n then (centerWeight m:ℝ)*P k else 0) + (priceAt m.n xs k:ℝ)*P k := by
    unfold adjusted Model.weights; split_ifs <;> push_cast <;> ring
  have cost : (priceCost m xs:ℝ) = ∑ k ∈ Finset.range (2*m.n+1), ((max 0 (adjusted m xs k)*edgeFactor m.n k:ℚ):ℝ) := by
    unfold priceCost; rw [Rat.cast_list_sum,List.map_map,← List.sum_toFinset _ List.nodup_range,
      show (List.range (2*m.n+1)).toFinset = Finset.range (2*m.n+1) by ext; simp]; rfl
  change (∑ k ∈ Finset.range (2*m.n+1),m.weights k*P k) ≤ _
  simp_rw [each,Finset.sum_add_distrib]
  rw [payments_sum m.n xs P (fun a ha => (valid a ha).2.1)]
  have sumRem := Finset.sum_le_sum (fun (k : ℕ) (_ : k ∈ Finset.range (2*m.n+1)) => rem k)
  rw [← Finset.sum_mul,← cost] at sumRem
  simp only [Finset.sum_ite_eq',Finset.mem_range,show m.n<2*m.n+1 by omega,ite_true] 
  have zp : P m.n = S 0 := by simp [P]
  rw [zp]
  unfold priceSlope; rw [Rat.cast_add]
  change _ ≤ (priceCost m xs:ℝ)*M + _*S 0
  linarith only [sumRem,sumV]

end
end MinimumOverlap.Certificate.Forms
