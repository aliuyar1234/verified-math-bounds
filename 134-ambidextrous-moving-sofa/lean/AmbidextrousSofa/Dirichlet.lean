import Mathlib.Data.List.Induction
import AmbidextrousSofa.CutEnergy
import AmbidextrousSofa.OrderedIntegral

namespace AmbidextrousSofa.Ordered

/-- Slopes run from the leftmost negative node through the bridge to the
rightmost positive node. The value function supplies the intercept at a node. -/
noncomputable def dirichletPath {α : Type*} (s v : α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a::b::xs => (v b-v a)^2/(2*(s b-s a))+dirichletPath s v (b::xs)

noncomputable def firstVariation {α : Type*} (s v d : α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a::b::xs => (v b-v a)*(d b-d a)/(s b-s a)+firstVariation s v d (b::xs)

theorem dirichlet_expansion {α : Type*} (s v d : α → ℝ) (nodes : List α) :
    dirichletPath s (fun a => v a+d a) nodes =
      dirichletPath s v nodes + firstVariation s v d nodes + dirichletPath s d nodes := by
  induction nodes using List.twoStepInduction with
  | nil => simp [dirichletPath,firstVariation]
  | singleton a => simp [dirichletPath,firstVariation]
  | cons_cons a b xs ih₁ ih₂ =>
    rw [dirichletPath, dirichletPath, dirichletPath,firstVariation,ih₂ b]
    by_cases h : s b-s a=0
    · simp [h]
    · field_simp
      ring

noncomputable def D {N : ℕ} (t n b c : Fin (N+1) → ℝ) : ℝ :=
  dirichletPath (Sum.elim (fun i => -(n i)) t) (Sum.elim c b)
    (((List.finRange (N+1)).map Sum.inl) ++ ((List.finRange (N+1)).map Sum.inr))

noncomputable def totalEnergy {N : ℕ} (t n b c : Fin (N+1) → ℝ) (l r : ℝ) : ℝ :=
  D t n b c + orderedIntegral t n b c l r

end AmbidextrousSofa.Ordered
