import Domination.Completion
import Domination.ClaimF

export Domination (SimpleGraph degree IsDominating)

namespace Domination

theorem domination_bound (r : Row) {n : Nat} (G : SimpleGraph n)
    (hmin : ∀ v : Fin n, r.params.d ≤ degree G v) :
    ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ r.params.T*D.length ≤ r.params.w*n :=
  finish_of_good_moves r.params G (by cases r <;> decide) (good_move_exists r G hmin)

end Domination

theorem domination_min_degree_5 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 5 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 3104 * D.length ≤ 1019 * n := by
  intro hmin
  obtain ⟨D,nd,dom,bound⟩ := Domination.domination_bound .five G hmin
  change 6208*D.length ≤ 2038*n at bound
  exact ⟨D,nd,dom,by omega⟩

theorem domination_min_degree_6 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 6 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 400 * D.length ≤ 121 * n := by
  intro hmin
  obtain ⟨D,nd,dom,bound⟩ := Domination.domination_bound .six G hmin
  change 528000*D.length ≤ 159720*n at bound
  exact ⟨D,nd,dom,by omega⟩

theorem domination_min_degree_4 {n : Nat} (G : SimpleGraph n) :
    (∀ v : Fin n, 4 ≤ degree G v) →
      ∃ D : List (Fin n), D.Nodup ∧ IsDominating G D ∧ 369 * D.length ≤ 133 * n :=
  Domination.domination_bound .four G
