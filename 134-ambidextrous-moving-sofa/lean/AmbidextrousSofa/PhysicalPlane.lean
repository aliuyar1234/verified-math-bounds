import AmbidextrousSofa.AffinePlane
import AmbidextrousSofa.IntegralDomination
import AmbidextrousSofa.Auxiliary

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

private theorem scale_path {α : Type*} (s v : α → ℝ) (ls : List α) (h : ℝ) :
    dirichletPath s (fun i => h*v i) ls=h^2*dirichletPath s v ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [dirichletPath]
  | singleton a => simp [dirichletPath]
  | cons_cons a b xs _ ih =>
    simp only [dirichletPath,ih b]
    ring

theorem D_scale {m : ℕ} (T n B C : Fin (m+1) → ℝ) (h : ℝ) :
    D T n (fun i => h*B i) (fun i => h*C i)=h^2*D T n B C := by
  have he : Sum.elim (fun i => h*C i) (fun i => h*B i)=fun i => h*Sum.elim C B i := by
    funext i;cases i <;>rfl
  unfold D
  rw [he,scale_path]

theorem D_shift {m : ℕ} (T n B C f g : Fin (m+1) → ℝ) (z : ℝ) :
    D T n (fun i => B i+z*f i) (fun i => C i+z*g i)=
      D T n B C+z*edgeGradient T n B C f g+z^2*D T n f g := by
  rw [D_ray,edgeGradient_eq,D_scale]

/-- From a pair of finite-pose losses, one of the two turns meets the
one-turn area test at the indicated original-area threshold. -/
theorem one_turn {s : Set Plane} {z T : ℝ} (hs : IsCompact s) (proj : Prod.fst '' s=Icc 0 1)
    (box : ∀ p ∈ s, p.2 ∈ Icc 0 z) (p q : List PoseSupport)
    (h₁ : ∀ r ∈ p, r.valid s z) (h₂ : ∀ r ∈ q, r.valid (flipY z '' s) z)
    (large : T*z^2 ≤ (volume s).toReal) :
    2*turnEnergy p ≤ z-T*z^2 ∨ 2*turnEnergy q ≤ z-T*z^2 := by
  have hh := separated_turn_areas hs proj box p q h₁ h₂
  rcases le_total (turnEnergy p) (turnEnergy q) with h | h
  · left;linarith
  · right;linarith

/-- The area inequality uses the two wing integrals and a pointwise upper bound on the
tents in the chosen central interval. The test applies to any valid affine support. -/
theorem area_from_profile {m : ℕ} (T n B C f g : Fin (m+1) → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hk : ∀ i, 0<T i+n i) (profile : ℝ → ℝ) (hi : IntegrableOn profile (Icc l r))
    (z threshold t outer outside tangent : ℝ)
    (pointwise : ∀ i x, x ∈ Icc l r →
      tent (T i) (n i) (B i+z*f i) (C i+z*g i) x ≤ profile x)
    (outer_bound : D T n B C + prefixLoss (1/4) t (B 0)+prefixLoss (1/4) t (C (Fin.last m))-
      (B 0-C (Fin.last m))^2/(4*t) ≤ outer)
    (area : 2*(outer+(∫ x in l..r, profile x)+outside) ≤ z-threshold*z^2)
    (plane : tangent ≤ totalEnergy T n (fun i => B i+z*f i) (fun i => C i+z*g i) l r) :
    2*tangent+2*outside+2*J t (B 0) (C (Fin.last m))-2-z ≤
      V (2*D T n f g-threshold) z (edgeGradient T n B C f g) := by
  apply ordered_area_row (loss:=outer+(∫ x in l..r, profile x)) area
  have hI := orderedIntegral_le_profile T n (fun i => B i+z*f i) (fun i => C i+z*g i)
    hlr hk profile hi pointwise
  unfold totalEnergy at plane
  rw [D_shift] at plane
  linarith only [plane,hI,outer_bound]

end AmbidextrousSofa.Ordered
