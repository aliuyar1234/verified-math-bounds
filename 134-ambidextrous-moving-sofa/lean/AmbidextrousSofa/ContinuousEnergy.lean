import AmbidextrousSofa.Ray
import AmbidextrousSofa.OrderedIntegral

namespace AmbidextrousSofa.Ordered
open Set

private theorem dirichlet_continuous {α : Type*} (s v d : α → ℝ) (ls : List α) :
    Continuous (fun x : ℝ => dirichletPath s (fun i => v i+x*d i) ls) := by
  induction ls using List.twoStepInduction with
  | nil => exact continuous_const
  | singleton a => exact continuous_const
  | cons_cons a b xs _ ih =>
    simp only [dirichletPath]
    exact (by fun_prop : Continuous (fun h : ℝ =>
      ((v b+h*d b)-(v a+h*d a))^2/(2*(s b-s a)))).add (ih b)

theorem D_ray_continuous {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) :
    Continuous (fun h : ℝ => D T n (fun i => B i+h*db i) (fun i => C i+h*dc i)) := by
  have he (h : ℝ) :
      Sum.elim (fun i => C i+h*dc i) (fun i => B i+h*db i) =
      fun i => Sum.elim C B i+h*Sum.elim dc db i := by
    funext i
    cases i <;> rfl
  simp only [D,he]
  exact dirichlet_continuous ..

theorem ray_energy_continuous {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (l r : ℝ) :
    Continuous (fun h : ℝ => totalEnergy T n (fun i => B i+h*db i) (fun i => C i+h*dc i) l r) := by
  apply (D_ray_continuous T n B C db dc).add
  apply (partitions_compact N l r).continuous_sSup
  change Continuous (fun v : ℝ × (Fin (N+2) → ℝ) =>
    partitionValue T n (fun i => B i+v.1*db i) (fun i => C i+v.1*dc i) v.2)
  unfold partitionValue armIntegral clippedPeak
  fun_prop

theorem orderedIntegral_singleton {N : ℕ} (T n B C : Fin (N+1) → ℝ) (l : ℝ) :
    orderedIntegral T n B C l l = 0 := by
  obtain ⟨p,hp,ho⟩ := optimal_partition T n B C (le_refl l)
  have he (i) : p i = l := (hp.2.1 ▸ hp.2.2 (Fin.le_last i)).antisymm (hp.1 ▸ hp.2.2 (Fin.zero_le i))
  rw [← ho]
  unfold partitionValue
  simp [he,clippedPeak,armIntegral]

end AmbidextrousSofa.Ordered
