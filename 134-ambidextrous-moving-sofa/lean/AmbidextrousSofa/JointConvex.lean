import AmbidextrousSofa.LocalPlane
import AmbidextrousSofa.ContinuousEnergy
import AmbidextrousSofa.LocalSupport

namespace AmbidextrousSofa.Ordered
open Set Filter
open scoped Topology

theorem D_nonneg {N : ℕ} (T n B C : Fin (N+1) → ℝ) (ok : ScheduleOK T n) : 0 ≤ D T n B C := by
  rw [D_eq_prefix]
  apply div_nonneg _ (by norm_num)
  exact prefixEnergy_mono (Nat.zero_le _) (node_strict ok)

private theorem local_plane_all {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r : ℝ} (hlr : l ≤ r) :
    ∃ k : ℝ, ∀ᶠ h : ℝ in 𝓝 0, totalEnergy T n B C l r+h*k ≤
        totalEnergy T n (fun i => B i+h*db i) (fun i => C i+h*dc i) l r := by
  rcases hlr.lt_or_eq with hl | rfl
  · obtain ⟨p,hp,ho⟩ := optimal_partition T n B C hl.le
    exact ⟨_,maximizing_local_plane T n B C db dc ok hl hp ho⟩
  · refine ⟨D T n (fun i => B i+db i) (fun i => C i+dc i)-D T n B C-D T n db dc,?_⟩
    filter_upwards with h
    simp only [totalEnergy,orderedIntegral_singleton,add_zero]
    rw [D_ray T n B C db dc h]
    exact le_add_of_nonneg_right (D_nonneg T n (fun i => h*db i) (fun i => h*dc i) ok)

noncomputable def rayEnergy {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (l r h : ℝ) : ℝ :=
  totalEnergy T n (fun i => B i+h*db i) (fun i => C i+h*dc i) l r

private theorem combine (b d : ℝ) (x y : ℝ) : b+x*d+(y-x)*d = b+y*d := by ring

/-- All intercepts may move together. No uniqueness or nondegeneracy of an optimal partition
is required, and the interval may have length zero. -/
theorem joint_chord {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r a d : ℝ} (hlr : l ≤ r) (had : a<d) (x : ℝ) (hx : x ∈ Icc a d) :
    (d-a)*rayEnergy T n B C db dc l r x ≤
      (d-x)*rayEnergy T n B C db dc l r a+(x-a)*rayEnergy T n B C db dc l r d := by
  apply chord_of_local_support had (ray_energy_continuous T n B C db dc l r).continuousOn _ x hx
  intro z _
  obtain ⟨k,hk⟩ := local_plane_all T n (fun i => B i+z*db i) (fun i => C i+z*dc i) db dc ok hlr
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hk
  refine ⟨k,ε,hε,?_⟩
  intro y hy
  have he := hh (y:=y-z) (by simpa only [Real.dist_eq,sub_zero] using hy)
  simpa only [rayEnergy,combine,mul_comm (y-z) k] using he

/-- The slope at *any* maximizing reference cut vector supports the energy globally.
It consists of the derivative of the discrete quadratic energy and the negative left
and right arm lengths of each positive segment. -/
theorem supporting_plane {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (ok : ScheduleOK T n)
    {l r : ℝ} (hlr : l<r) {p : Fin (N+2) → ℝ} (hp : p ∈ partitions N l r)
    (opt : partitionValue T n B C p=orderedIntegral T n B C l r) :
    totalEnergy T n B C l r+tangentSlope T n B C db dc l r p ≤
      totalEnergy T n (fun i => B i+db i) (fun i => C i+dc i) l r := by
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (maximizing_local_plane T n B C db dc ok hlr hp opt)
  let h := min ε 1 / 2
  have hpos : 0<h := half_pos (lt_min hε zero_lt_one)
  have he : h<ε := by
    have := min_le_left ε 1
    dsimp [h]
    linarith
  have h1 : h≤1 := by
    have := min_le_right ε 1
    dsimp [h]
    linarith
  have lo := hh (y:=h) (by simpa [Real.dist_eq,abs_of_pos hpos] using he)
  have hi := joint_chord T n B C db dc ok hlr.le (a:=0) (d:=1) zero_lt_one h ⟨hpos.le,h1⟩
  simp only [rayEnergy,sub_zero,one_mul,zero_mul,add_zero] at hi
  by_contra! hbad
  nlinarith only [lo,hi,mul_neg_of_pos_of_neg hpos (sub_neg.mpr hbad)]

end AmbidextrousSofa.Ordered
