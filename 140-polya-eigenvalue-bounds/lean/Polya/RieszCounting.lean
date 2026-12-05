import Polya.WeylTrace

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory intervalIntegral

private def stepAt (e t : ℝ) : ℝ := if e<t then 1 else 0
private theorem step_mono (e : ℝ) : Monotone (stepAt e) := by
  intro u v huv
  unfold stepAt
  split_ifs <;> norm_num <;> linarith

theorem riesz_step (e R : ℝ) (he : 0≤e) (hr : e≤R) :
    (∫ t in (0:ℝ)..R, stepAt e t)=R-e := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=e) (c:=R)
    (step_mono e).intervalIntegrable (step_mono e).intervalIntegrable]
  have first : (∫ t in (0:ℝ)..e, stepAt e t)=0 := by
    calc
      _ = ∫ _ in (0:ℝ)..e, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have h : t ≤ e := ((uIcc_of_le he ▸ ht).2)
        simp [stepAt,not_lt.mpr h]
      _ = 0 := by simp
  have last : (∫ t in e..R, stepAt e t) = ∫ _ in e..R, (1:ℝ) := by
    rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht=>by simp [stepAt,ht.1])
  rw [first,last,intervalIntegral.integral_const]; simp

/-- Layer-cake bound for any finite low-energy set. Each eigenvalue below
t counts at most once in the full counting function. -/
theorem finite_riesz_bound {I : Type*} (ss : Finset I) (x : I → ℝ) (N : ℝ→ℝ) (R : ℝ)
    (hR : 0≤R) (bounds : ∀ i ∈ ss, 0≤x i ∧ x i≤R) (mono : Monotone N)
    (count : ∀ t, t∈Set.Icc (0:ℝ) R → ∑ i ∈ ss, (if x i<t then (1:ℝ) else 0) ≤ N t) :
    ∑ i ∈ ss, (R-x i) ≤ ∫ t in (0:ℝ)..R, N t := by
  have intg (i) : IntervalIntegrable (stepAt (x i)) volume 0 R := (step_mono _).intervalIntegrable
  have eq : ∑ i ∈ ss, (R-x i) = ∫ t in (0:ℝ)..R, ∑ i ∈ ss, stepAt (x i) t := by
    rw [intervalIntegral.integral_finsetSum (fun i _=>intg i)]
    exact Finset.sum_congr rfl fun i hi=>(riesz_step (x i) R (bounds i hi).1 (bounds i hi).2).symm
  rw [eq]
  have hsum : IntervalIntegrable (fun t => ∑ i ∈ ss, stepAt (x i) t) volume 0 R := by
    convert IntervalIntegrable.sum ss (fun i _=>intg i) using 1
    funext t
    simp [Finset.sum_apply]
  exact intervalIntegral.integral_mono_on hR hsum mono.intervalIntegrable count

end Polya

