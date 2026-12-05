import AmbidextrousSofa.JointConvex

namespace AmbidextrousSofa.Ordered
open Set

/-- Joint convexity on the full product of real intercept spaces. -/
theorem totalEnergy_convexOn {N : ℕ} (T n : Fin (N+1) → ℝ) (ok : ScheduleOK T n) {l r : ℝ} (hlr : l ≤ r) :
    ConvexOn ℝ univ (fun u : (Fin (N+1) → ℝ) × (Fin (N+1) → ℝ) => totalEnergy T n u.1 u.2 l r) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  let db := fun i => v.1 i-u.1 i
  let dc := fun i => v.2 i-u.2 i
  have hh := joint_chord T n u.1 u.2 db dc ok hlr (a:=0) (d:=1) zero_lt_one b ⟨hb,by linarith⟩
  have h₁ : (fun i => u.1 i+b*db i)=(a • u+b • v).1 := by
    funext i
    change u.1 i+b*(v.1 i-u.1 i)=a*u.1 i+b*v.1 i
    nlinarith only [congrArg (fun w : ℝ => w*u.1 i) hab]
  have h₂ : (fun i => u.2 i+b*dc i)=(a • u+b • v).2 := by
    funext i
    change u.2 i+b*(v.2 i-u.2 i)=a*u.2 i+b*v.2 i
    nlinarith only [congrArg (fun w : ℝ => w*u.2 i) hab]
  simp only [rayEnergy,sub_zero,one_mul,zero_mul,add_zero,h₁,h₂] at hh
  simpa only [db,dc,add_sub_cancel,show 1-b=a by linarith,smul_eq_mul] using hh

end AmbidextrousSofa.Ordered
