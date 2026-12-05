import AmbidextrousSofa.OrderedIntegral
import AmbidextrousSofa.TurnSeparation

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory intervalIntegral

private theorem sum_segments {N : ℕ} (p : Fin (N+1) → ℝ) (f : ℝ → ℝ)
    (hi : ∀ i : Fin N, IntervalIntegrable f volume (p i.castSucc) (p i.succ)) :
    (∑ i : Fin N, ∫ x in p i.castSucc..p i.succ, f x)=∫ x in p 0..p (Fin.last N), f x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    have hh := ih (fun i => p i.succ) (fun i => hi i.succ)
    simp only [Fin.succ_castSucc] at hh ⊢
    rw [hh]
    have ha : IntervalIntegrable f volume (p 1) (p (Fin.last (N+1))) := by
      have chain (k : ℕ) (u : Fin (k+1) → ℝ)
          (good : ∀ i : Fin k, IntervalIntegrable f volume (u i.castSucc) (u i.succ)) :
          IntervalIntegrable f volume (u 0) (u (Fin.last k)) := by
        induction k with
        | zero => exact IntervalIntegrable.refl
        | succ k h => exact (good 0).trans (h (fun i => u i.succ) (fun i => good i.succ))
      exact chain N (fun i => p i.succ) (fun i => hi i.succ)
    exact integral_add_adjacent_intervals (hi 0) ha

/-- A pointwise upper bound on the candidate tents bounds the optimized ordered integral. -/
theorem orderedIntegral_le_profile {N : ℕ} (T n B C : Fin (N+1) → ℝ)
    {l r : ℝ} (hlr : l ≤ r) (hk : ∀ i, 0<T i+n i) (f : ℝ → ℝ)
    (hint : IntegrableOn f (Icc l r))
    (major : ∀ i x, x ∈ Icc l r → tent (T i) (n i) (B i) (C i) x ≤ f x) :
    orderedIntegral T n B C l r ≤ ∫ x in l..r, f x := by
  obtain ⟨p,hp,ho⟩ := optimal_partition T n B C hlr
  rw [← ho,partitionValue_eq_integrals T n B C hk hp]
  have hi (i : Fin (N+1)) : IntervalIntegrable f volume (p i.castSucc) (p i.succ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hp.2.2 (Fin.castSucc_le_succ i))]
    apply hint.mono_set
    intro x hx
    exact ⟨(hp.1 ▸ hp.2.2 (Fin.zero_le i.castSucc)).trans hx.1.le,hx.2.trans (hp.2.1 ▸ hp.2.2 (Fin.le_last i.succ))⟩
  have he := sum_segments p f hi
  rw [hp.1,hp.2.1] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  apply intervalIntegral.integral_mono_on (hp.2.2 (Fin.castSucc_le_succ i))
    ((by unfold tent;fun_prop : Continuous (tent (T i.rev) (n i.rev) (B i.rev) (C i.rev))).intervalIntegrable _ _)
    (hi i)
  intro x hx
  exact major i.rev x ⟨(hp.1 ▸ hp.2.2 (Fin.zero_le i.castSucc)).trans hx.1,hx.2.trans (hp.2.1 ▸ hp.2.2 (Fin.le_last i.succ))⟩

end AmbidextrousSofa.Ordered
