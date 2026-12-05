import AmbidextrousSofa.Tent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory intervalIntegral

noncomputable def tent (t n b c x : ℝ) : ℝ := min (t*x-b) (n*(1-x)-c)

private theorem affine_integral (a b l r : ℝ) :
    (∫ x in l..r, a*x+b) = a*(r^2-l^2)/2+b*(r-l) := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => a*x)).intervalIntegrable l r)
    (continuous_const.intervalIntegrable l r), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem integral_tent {t n b c l r : ℝ} (hk : 0 < t+n) (hlr : l ≤ r) :
    (∫ x in l..r, tent t n b c x) =
      armIntegral t n b c l r (clippedPeak t n b c l r) := by
  let q := clippedPeak t n b c l r
  let a := (n-c+b)/(t+n)
  have hq : q ∈ Icc l r := clippedPeak_mem hlr
  have hc : Continuous (tent t n b c) := by unfold tent; fun_prop
  rw [← integral_add_adjacent_intervals (b := q) (hc.intervalIntegrable l q) (hc.intervalIntegrable q r)]
  have h₁ : (∫ x in l..q, tent t n b c x) = ∫ x in l..q, t*x+(-b) := by
    apply integral_congr_Ioo_of_le hq.1
    intro x hx
    have hh : x < max l (min r a) := hx.2
    have ha := ((lt_max_iff.mp hh).resolve_left hx.1.not_gt).trans_le (min_le_right r a)
    have h := (lt_div_iff₀ hk).mp ha
    rw [tent, min_eq_left (by linarith : t*x-b ≤ n*(1-x)-c)]
    ring
  have h₂ : (∫ x in q..r, tent t n b c x) = ∫ x in q..r, (-n)*x+(n-c) := by
    apply integral_congr_Ioo_of_le hq.2
    intro x hx
    have hh : max l (min r a) < x := hx.1
    have ha := (min_lt_iff.mp ((le_max_right l _).trans_lt hh)).resolve_left hx.2.not_gt
    have h := (div_lt_iff₀ hk).mp ha
    rw [tent, min_eq_right (by linarith : n*(1-x)-c ≤ t*x-b)]
    ring
  rw [h₁,h₂,affine_integral,affine_integral]
  change _ = armIntegral t n b c l r q
  unfold armIntegral
  ring

/-- Boundary coordinates for N+1 labels, from the highest label on the left
to the lowest on the right. Repeated coordinates allow unused labels. -/
def partitions (N : ℕ) (l r : ℝ) : Set (Fin (N+2) → ℝ) :=
  {p | p 0 = l ∧ p (Fin.last (N+1)) = r ∧ Monotone p}

theorem partitions_compact (N : ℕ) (l r : ℝ) : IsCompact (partitions N l r) := by
  let box : Set (Fin (N+2) → ℝ) := univ.pi (fun _ => Icc l r)
  apply (isCompact_univ_pi (fun _ : Fin (N+2) => isCompact_Icc (a:=l) (b:=r))).of_isClosed_subset
  · have hm : IsClosed {p : Fin (N+2) → ℝ | Monotone p} := by
      have he : {p : Fin (N+2) → ℝ | Monotone p} =
          ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {p : Fin (N+2) → ℝ | p i ≤ p j} := by
        ext p
        simp [Monotone]
      rw [he]
      exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j)))
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).inter hm)
  · intro p hp k _
    exact ⟨hp.1 ▸ hp.2.2 (Fin.zero_le k), hp.2.1 ▸ hp.2.2 (Fin.le_last k)⟩

theorem partitions_nonempty (N : ℕ) {l r : ℝ} (hlr : l ≤ r) : (partitions N l r).Nonempty := by
  let p := fun i : Fin (N+2) => if i = Fin.last (N+1) then r else l
  have hne : (0 : Fin (N+2)) ≠ Fin.last (N+1) := by simp
  refine ⟨p, by simp [p,hne], by simp [p], ?_⟩
  intro i j hij
  by_cases hi : i = Fin.last (N+1)
  · have hj : j = Fin.last (N+1) := (Fin.le_last _).antisymm (hi ▸ hij)
    simp [p,hi,hj]
  · by_cases hj : j = Fin.last (N+1) <;> simp [p,hi,hj,hlr]

noncomputable def partitionValue {N : ℕ} (t n b c : Fin (N+1) → ℝ)
    (p : Fin (N+2) → ℝ) : ℝ :=
  ∑ i : Fin (N+1), armIntegral (t i.rev) (n i.rev) (b i.rev) (c i.rev)
    (p i.castSucc) (p i.succ)
    (clippedPeak (t i.rev) (n i.rev) (b i.rev) (c i.rev) (p i.castSucc) (p i.succ))

noncomputable def orderedIntegral {N : ℕ} (t n b c : Fin (N+1) → ℝ) (l r : ℝ) : ℝ :=
  sSup (partitionValue t n b c '' partitions N l r)

theorem partitionValue_continuous {N : ℕ} (t n b c : Fin (N+1) → ℝ) :
    Continuous (partitionValue t n b c) := by
  unfold partitionValue armIntegral clippedPeak
  fun_prop

theorem optimal_partition {N : ℕ} (t n b c : Fin (N+1) → ℝ) {l r : ℝ} (hlr : l ≤ r) :
    ∃ p ∈ partitions N l r, partitionValue t n b c p = orderedIntegral t n b c l r :=
  ((partitions_compact N l r).image (partitionValue_continuous ..)).sSup_mem
    ((partitions_nonempty N hlr).image _)

theorem partitionValue_eq_integrals {N : ℕ} (t n b c : Fin (N+1) → ℝ)
    (hk : ∀ i, 0 < t i+n i) {l r : ℝ} {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r) :
    partitionValue t n b c p =
      ∑ i : Fin (N+1), ∫ x in p i.castSucc..p i.succ, tent (t i.rev) (n i.rev) (b i.rev) (c i.rev) x := by
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_tent (hk i.rev) (hp.2.2 (Fin.castSucc_le_succ i))).symm

end AmbidextrousSofa.Ordered
