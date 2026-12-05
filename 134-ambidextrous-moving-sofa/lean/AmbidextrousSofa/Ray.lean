import AmbidextrousSofa.Dirichlet

namespace AmbidextrousSofa.Ordered

private theorem path_ray {α : Type*} (s v d : α → ℝ) (ls : List α) (h : ℝ) :
    dirichletPath s (fun a => v a+h*d a) ls =
      dirichletPath s v ls + h*(dirichletPath s (fun a => v a+d a) ls-dirichletPath s v ls-dirichletPath s d ls) +
        dirichletPath s (fun a => h*d a) ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [dirichletPath]
  | singleton a => simp [dirichletPath]
  | cons_cons a b xs _ ih =>
    simp only [dirichletPath] at ⊢
    rw [ih b]
    ring

theorem D_ray {N : ℕ} (T n B C db dc : Fin (N+1) → ℝ) (h : ℝ) :
    D T n (fun i => B i+h*db i) (fun i => C i+h*dc i) =
      D T n B C+h*(D T n (fun i => B i+db i) (fun i => C i+dc i)-D T n B C-D T n db dc) +
        D T n (fun i => h*db i) (fun i => h*dc i) := by
  have he (f g f' g' : Fin (N+1) → ℝ) (h : ℝ) :
      Sum.elim (fun i => f i+h*f' i) (fun i => g i+h*g' i) =
        (fun i => Sum.elim f g i+h*Sum.elim f' g' i) := by funext i; cases i <;> rfl
  have ha :
      Sum.elim (fun i => C i+dc i) (fun i => B i+db i) =
        (fun i => Sum.elim C B i+Sum.elim dc db i) := by funext i; cases i <;> rfl
  have hm :
      Sum.elim (fun i => h*dc i) (fun i => h*db i) =
        (fun i => h*Sum.elim dc db i) := by funext i; cases i <;> rfl
  unfold D
  rw [he,ha,hm]
  exact path_ray .. 

theorem arm_ray (T n B C db dc h l r q : ℝ) :
    armIntegral T n (B+h*db) (C+h*dc) l r q =
      armIntegral T n B C l r q+h*(-db*(q-l)-dc*(r-q)) := by
  unfold armIntegral
  ring

theorem list_sum_ray {α : Type*} (xs : List α) (f g : α → ℝ) (h : ℝ) :
    (xs.map (fun x => f x+h*g x)).sum = (xs.map f).sum+h*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

end AmbidextrousSofa.Ordered
