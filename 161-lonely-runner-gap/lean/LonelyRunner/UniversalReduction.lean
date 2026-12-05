import LonelyRunner.DenseLayer

open MeasureTheory

namespace LonelyRunner

/-- Supply the dense upper estimate only on the large, separated branch to obtain
both exact universal conclusions. The right-hand side is R3's certified target. -/
theorem universal_bounds_of_layer_upper {V : Finset ℕ} (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hupper : let W := V \ hasClosePredecessor V (2^109)
      2^116 ≤ V.card → 256*(V.card-W.card) ≤ V.card →
      (∀ u ∈ W, ∀ v ∈ W, u < v → 2^109 < v / Nat.gcd u v) →
      volume.real (uncovered V (1/(2*V.card))) ≤ 1/(2:ℝ)^117 →
      (∫ t in (0:ℝ)..607255/10^6, denseTail V W t) ≤ 146588/10^6) :
    (1:ℝ)/2^117 < volume.real (uncovered V (1/(2*V.card))) ∧
      ∃ t : ℝ, ∀ v ∈ V, (1+1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t) := by
  have hm : (1:ℝ)/2^117 < volume.real (uncovered V (1/(2*V.card))) := by
    by_contra! hfail
    have hlarge : 2^116 ≤ V.card := by
      by_contra! h; exact (not_lt_of_ge hfail) (uncovered_measure_below_two_pow_116 hn hp h)
    let A := hasClosePredecessor V (2^109)
    let W := V \ A
    have hA : A ⊆ V := Finset.filter_subset _ _
    have hcard : W.card = V.card-A.card := Finset.card_sdiff_of_subset hA
    have hcount := r3_deletion_budget hn hp hfail
    change 256*A.card ≤ V.card at hcount
    have hdel : 256*(V.card-W.card) ≤ V.card := by rw [hcard]; have := Finset.card_le_card hA; omega
    have H := hupper hlarge hdel (fun u hu v hv huv => remaining_heights_exceed V _ (Finset.mem_sdiff.mp hu).1 hv huv) hfail
    rw [integral_denseTail V _ Finset.sdiff_subset hn hp] at H
    exact (not_lt_of_ge (le_trans H (by norm_num))) (dense_layer_mass hn hp hfail)
  exact ⟨hm,gap_of_uncovered_measure hn hp (by norm_num : (1:ℝ) < 2^117) hm⟩

end LonelyRunner
