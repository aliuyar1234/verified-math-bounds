import RingLoading.Cycle
import RingLoading.Sheets

open RingLoading

def partialSum {m : ℕ} (z : Fin m → ℝ) (k : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < (k : ℕ) then z i else 0

/-- Universal C₉₅ ≤ 5/4 bound for all real pairs with uᵢ + vᵢ ≤ 1. -/
theorem ring_loading_constant_le_five_fourths
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (5 / 4 : ℝ) := by
  change FinBound u v (5/4)
  convert unit_instance u v (fun i => ⟨hu i,hv i,hd i⟩) (h := 1/4) (by norm_num) le_rfl
    (fun i _ _ => Or.inl (by unfold GoodSize; rcases le_total (u i+v i) (1/2) with H|H
                             · left; linarith
                             · right; linarith)) using 1; norm_num

/-- Instance-dependent bound when at most one demand lies strictly between
the two size thresholds. -/
theorem ring_loading_instance_bound
    (m : ℕ) (D h : ℝ) (hD : 0 ≤ D) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 4)
    (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ D)
    (hexcept : ∀ i j : Fin m, i ≠ j →
      (u i + v i ≤ 2 * h * D ∨ (1 - 2 * h) * D ≤ u i + v i) ∨
      (u j + v j ≤ 2 * h * D ∨ (1 - 2 * h) * D ≤ u j + v j)) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (1 + h) * D :=
  scaled_instance D h hD hh0 hh1 u v hu hv hd hexcept

/-- Theorem 4 for demands at most one half or exactly one, with a half demand. -/
theorem ring_loading_half_or_one_le_nine_eighths
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i + v i ≤ 1 / 2 ∨ u i + v i = 1)
    (hhalf : ∃ i, u i + v i = 1 / 2) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m + 1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (9 / 8 : ℝ) := by
  change FinBound u v (9/8)
  have reg (i) : u i+v i ≤ 1/4 ∨ 1/2-1/4 ≤ u i+v i := by
    norm_num; exact le_total _ _
  convert half_bound u v hu hv hd hhalf (by norm_num : (0:ℝ) ≤ 1/4) le_rfl reg using 1; norm_num

/-- The three discrete sizes have a unit bound, including when a half demand is absent. -/
theorem ring_loading_three_sizes_le_one
    (m : ℕ) (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i + v i = 0 ∨ u i + v i = 1/2 ∨ u i + v i = 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m+1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ 1 := by
  change FinBound u v 1
  by_cases half : ∃ i, u i+v i=1/2
  · have size (i) : u i+v i ≤ 1/2 ∨ u i+v i=1 := by rcases hd i with H|H|H <;> simp [H]
    have reg (i) : u i+v i ≤ 0 ∨ 1/2-0 ≤ u i+v i := by rcases hd i with H|H|H <;> norm_num [H]
    convert half_bound u v hu hv size half (by norm_num : (0:ℝ) ≤ 0) (by norm_num) reg using 1; norm_num
  · have size (i) : 0 ≤ u i ∧ 0 ≤ v i ∧ u i+v i ≤ 1 := by
      refine ⟨hu i,hv i,?_⟩; rcases hd i with H|H|H <;> norm_num [H]
    have reg (i) : GoodSize (u i) (v i) 0 := by
      rcases hd i with H|H|H
      · simp [GoodSize,H]
      · exact (half ⟨i,H⟩).elim
      · simp [GoodSize,H]
    simpa using unit_instance u v size (h := 0) le_rfl (by norm_num) (fun i _ _ => Or.inl (reg i))

/-- The half-demand bound in the units of the original instance. -/
theorem ring_loading_half_or_full_scaled
    (m : ℕ) (D : ℝ) (hD : 0 ≤ D) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i + v i ≤ D/2 ∨ u i + v i = D)
    (half : ∃ i, u i + v i = D/2) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m+1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ (9/8)*D := by
  apply rescale u v D (9/8) hD hu hv (fun i => by rcases hd i with H|H <;> linarith)
  intro pos
  apply ring_loading_half_or_one_le_nine_eighths m _ _ (fun i => div_nonneg (hu i) hD)
    (fun i => div_nonneg (hv i) hD)
  · intro i
    rw [← add_div]
    rcases hd i with H|H
    · left; apply (div_le_iff₀ pos).mpr; linarith
    · right; rw [H,div_self pos.ne']
  · obtain ⟨i,H⟩ := half
    exact ⟨i,by rw [← add_div,div_eq_iff pos.ne']; linarith⟩

/-- Demands of size zero, half, or full have discrepancy at most D. -/
theorem ring_loading_three_sizes_scaled
    (m : ℕ) (D : ℝ) (hD : 0 ≤ D) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, u i + v i = 0 ∨ u i + v i = D/2 ∨ u i + v i = D) :
    ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin (m+1), |2 * partialSum z k - partialSum z (Fin.last m)| ≤ D := by
  change FinBound u v D
  rw [← one_mul D]
  apply rescale u v D 1 hD hu hv (fun i => by rcases hd i with H|H|H <;> linarith)
  intro pos
  apply ring_loading_three_sizes_le_one m _ _ (fun i => div_nonneg (hu i) hD)
    (fun i => div_nonneg (hv i) hD)
  intro i
  rw [← add_div]
  rcases hd i with H|H|H
  · left; rw [H,zero_div]
  · right; left; apply (div_eq_iff pos.ne').mpr; linarith
  · right; right; rw [H,div_self pos.ne']

/-- One unsplittable routing controls the increase on every edge of the cycle. -/
theorem ring_loading_unsplittable_bound
    (N K : ℕ) (_hN : 2 ≤ N) (s t : Fin K → Fin N) (hne : ∀ i, s i ≠ t i)
    (d a b : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∀ i, a i + b i = d i) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ i, d i ≤ D) :
    ∃ c : Fin K → Bool, ∀ e : Fin N,
      unsplittableLoad s t d c e ≤ splitLoad s t a b e + (5 / 4 : ℝ) * D :=
  cycle_bound s t hne d a b ha hb hsum D hD hd

/-- The maximum edge load, for a cycle of length at least two. -/
noncomputable def peakLoad {N : ℕ} (hN : 2 ≤ N) (load : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,by omega⟩, Finset.mem_univ _⟩ load

theorem ring_loading_peak_bound
    (N K : ℕ) (hN : 2 ≤ N) (s t : Fin K → Fin N) (hne : ∀ i, s i ≠ t i)
    (d a b : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∀ i, a i + b i = d i) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ i, d i ≤ D) :
    ∃ c : Fin K → Bool,
      peakLoad hN (unsplittableLoad s t d c) ≤ peakLoad hN (splitLoad s t a b) + (5 / 4 : ℝ) * D := by
  obtain ⟨c,H⟩ := ring_loading_unsplittable_bound N K hN s t hne d a b ha hb hsum D hD hd
  refine ⟨c,Finset.sup'_le _ _ (fun e he => (H e).trans (add_le_add_left ?_ _))⟩
  exact Finset.le_sup' (s := Finset.univ) (splitLoad s t a b) he

#print axioms ring_loading_constant_le_five_fourths
#print axioms ring_loading_instance_bound
#print axioms ring_loading_half_or_one_le_nine_eighths
#print axioms ring_loading_three_sizes_le_one
#print axioms ring_loading_half_or_full_scaled
#print axioms ring_loading_three_sizes_scaled
#print axioms ring_loading_unsplittable_bound
#print axioms ring_loading_peak_bound
