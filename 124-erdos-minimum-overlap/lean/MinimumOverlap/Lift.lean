import MinimumOverlap.Step

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

def overlap (A B : Finset ℤ) (k : ℤ) : ℕ := (A.filter (fun a => a+k ∈ B)).card

private theorem pair_count (A B : Finset ℤ) (k : ℤ) :
    ((A ×ˢ B).filter (fun p => p.2-p.1 = k)).card = overlap A B k := by
  apply Finset.card_bij (fun p _ => p.1)
  · rintro ⟨a,b⟩ h
    obtain ⟨hab, hk⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_filter.mpr ⟨ha, (show a+k = b by dsimp at hk; omega) ▸ hb⟩
  · intro p hp q hq he
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (by omega)
  · intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
    exact ⟨(a,a+k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, by simp⟩, rfl⟩

private theorem tent_split (y : ℝ) (d k : ℤ) (hlo : (k : ℝ) ≤ y)
    (hhi : y ≤ k+1) :
    max 0 (1 - |(d : ℝ)-y|) =
    (if d = k then 1 - (y-k) else 0) + (if d = k+1 then y-k else 0) := by
  rcases lt_trichotomy d k with h | rfl | h
  · have hd : (d : ℝ) ≤ k-1 := by exact_mod_cast (show d ≤ k-1 by omega)
    simp [show d ≠ k by omega, show d ≠ k+1 by omega,
      abs_of_nonpos (show (d : ℝ)-y ≤ 0 by linarith)]
    linarith
  · simp [abs_of_nonpos (show (d : ℝ)-y ≤ 0 by linarith)]
    linarith
  · by_cases he : d = k+1
    · subst d
      have hk : k+1 ≠ k := by omega
      simp only [hk, ↓reduceIte, zero_add, Int.cast_add, Int.cast_one]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    · have hd : (k : ℝ)+2 ≤ d := by exact_mod_cast (show k+2 ≤ d by omega)
      simp [show d ≠ k by omega, he, abs_of_nonneg (show 0 ≤ (d : ℝ)-y by linarith),
        max_eq_left (show 1 - ((d : ℝ)-y) ≤ 0 by linarith)]

/-- Between adjacent grid shifts the correlation is exactly the affine interpolation
of the two corresponding counts, divided by the partition size. -/
theorem interpolate {n : ℕ} (hn : 0 < n) (A B : Finset ℤ) (t : ℝ) (k : ℤ)
    (hlo : (k : ℝ) ≤ n*t) (hhi : n*t ≤ k+1) :
    (∫ x, step n A x * step n B (x+t)) =
      ((1 - (n*t-k)) * overlap A B k + (n*t-k) * overlap A B (k+1)) / n := by
  rw [step_correlation hn]
  congr 1
  simp_rw [tent_split _ _ k hlo hhi]
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, pair_count, mul_zero, add_zero]
  ring

theorem exists_peak (A B : Finset ℤ) : ∃ k, ∀ j, overlap A B j ≤ overlap A B k := by
  let s := Set.range (overlap A B)
  have hb : BddAbove s := ⟨A.card, by
    rintro _ ⟨j,rfl⟩
    exact Finset.card_filter_le _ _⟩
  obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty (overlap A B)) hb
  exact ⟨k, fun j => hk ▸ le_csSup hb (mem_range_self j)⟩

/-- The extra endpoint from using the closed interval has measure zero at each shift. -/
theorem closed_complement_integral {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (t : ℝ) :
    (∫ x, step n A x * (Icc (0 : ℝ) 2).indicator (fun y => 1-step n A y) (x+t)) =
    ∫ x, step n A x * step n (Finset.Icc 1 (2 * (n : ℤ)) \ A) (x+t) := by
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (-t)] with x hx
  rw [← step_complement hn]
  have h : x+t ≠ 0 := by intro e; exact hx (by linarith)
  have hm : x+t ∈ Icc (0 : ℝ) 2 ↔ x+t ∈ Ioc (0 : ℝ) 2 := by
    simp only [mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨hl,hr⟩
    · exact ⟨lt_of_le_of_ne hl (Ne.symm h),hr⟩
    · exact ⟨hl.le,hr⟩
  simp only [Set.indicator, hm]

/-- Every universal continuous lower bound transfers to every balanced finite
partition, with exactly the same coefficient. -/
theorem discrete_of_continuous (c : ℝ)
    (hc : ∀ (f : ℝ → ℝ), Measurable f → Function.support f ⊆ Icc 0 2 →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∫ x, f x) = 1 → ∀ M : ℝ,
      (∀ t, (∫ x, f x * (Icc (0 : ℝ) 2).indicator (fun y => 1-f y) (x+t)) ≤ M) → c ≤ M)
    {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (2 * (n : ℤ)))
    (hcard : A.card = n) :
    ∃ k, c * n ≤ (overlap A (Finset.Icc 1 (2 * (n : ℤ)) \ A) k : ℝ) := by
  let B := Finset.Icc 1 (2 * (n : ℤ)) \ A
  obtain ⟨k,hk⟩ := exists_peak A B
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨k, (le_div_iff₀ hn').mp (hc (step n A) (step_measurable n A) (support_step hn hA)
    (step_bounds n A) (by rw [integral_step hn, hcard, div_self hn'.ne']) _ ?_)⟩
  intro t
  rw [closed_complement_integral hn]
  let j := ⌊(n : ℝ)*t⌋
  have hl : (j : ℝ) ≤ n*t := Int.floor_le _
  have hr : n*t ≤ (j : ℝ)+1 := (Int.lt_floor_add_one _).le
  rw [interpolate hn A B t j hl hr]
  apply div_le_div_of_nonneg_right _ hn'.le
  have hj : (overlap A B j : ℝ) ≤ overlap A B k := by exact_mod_cast hk j
  have hj' : (overlap A B (j+1) : ℝ) ≤ overlap A B k := by exact_mod_cast hk (j+1)
  calc
    _ ≤ (1-(n*t-j)) * overlap A B k + (n*t-j) * overlap A B k :=
      add_le_add (mul_le_mul_of_nonneg_left hj (by linarith))
        (mul_le_mul_of_nonneg_left hj' (by linarith))
    _ = _ := by ring


/-- The same transfer with natural-number labels. Shifted labels are compared
as integers, so a negative shift cannot wrap around to zero. -/
theorem discrete_nat_of_continuous (c : ℝ)
    (hc : ∀ (f : ℝ → ℝ), Measurable f → Function.support f ⊆ Icc 0 2 →
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∫ x, f x) = 1 → ∀ M : ℝ,
      (∀ t, (∫ x, f x * (Icc (0 : ℝ) 2).indicator (fun y => 1-f y) (x+t)) ≤ M) → c ≤ M)
    {n : ℕ} (hn : 0 < n) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * n))
    (hcard : A.card = n) :
    ∃ k : ℤ, c * n ≤ ((A.filter (fun (a : ℕ) =>
      (a : ℤ)+k ∈ (Finset.Icc 1 (2*n) \ A).image (fun b : ℕ => (b : ℤ)))).card : ℝ) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have he (b : ℕ) : e b = (b : ℤ) := rfl
  have hI : (Finset.Icc 1 (2*n)).map e = Finset.Icc 1 (2 * (n : ℤ)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
      rw [he, Finset.mem_Icc]
      exact_mod_cast Finset.mem_Icc.mp ha
    · intro hz
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hz
      refine Finset.mem_map.mpr ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
      rw [he]
      omega
  have hA' : A.map e ⊆ Finset.Icc 1 (2 * (n : ℤ)) := hI ▸ Finset.map_subset_map.mpr hA
  obtain ⟨k,hk⟩ := discrete_of_continuous c hc hn (A.map e) hA' (by simpa using hcard)
  refine ⟨k, ?_⟩
  suffices hh : overlap (A.map e) (Finset.Icc 1 (2 * (n : ℤ)) \ A.map e) k =
      (A.filter (fun (a : ℕ) => (a : ℤ)+k ∈ (Finset.Icc 1 (2*n) \ A).image (fun b : ℕ => (b : ℤ)))).card by
    simpa only [hh] using hk
  unfold overlap
  rw [← hI, ← Finset.map_sdiff, Finset.filter_map, Finset.card_map, Finset.map_eq_image]
  rfl

/-- At every shift, the partition with A = {1,4} has at most one pair. -/
theorem four_cells (k : ℤ) : overlap {1,4} {2,3} k ≤ 1 := by
  have h : ¬ (1+k ∈ ({2,3} : Finset ℤ) ∧ 4+k ∈ ({2,3} : Finset ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  unfold overlap
  by_cases h1 : 1+k ∈ ({2,3} : Finset ℤ)
  · have h4 : 4+k ∉ ({2,3} : Finset ℤ) := fun h4 => h ⟨h1,h4⟩
    simp only [Finset.filter_insert, Finset.filter_singleton, h1, h4, ↓reduceIte]
    decide
  · simp only [Finset.filter_insert, Finset.filter_singleton, h1, ↓reduceIte]
    split <;> decide

end
end MinimumOverlap
