import ReedConjecture.Expectation
import ReedConjecture.Provenance
namespace Reed

def Feasible (w : Witness) (mass : Fin 156 → Rat) (saving : Rat) :=
  ∀ q ∈ w.rows, if q.1.offer then
    Duality.avg (List.finRange 156) (fun i => mass i*rowAverage w q.1 i) ≤ saving
  else 0 ≤ Duality.avg (List.finRange 156) (fun i => mass i*rowAverage w q.1 i)

theorem reed_distribution (a : Rat) (lo : 3/5 ≤ a) (hi : a ≤ 1) :
    ∃ w ∈ highIntervals, w.lo ≤ a ∧ a ≤ w.hi ∧
      ∀ (mass : Fin 156 → Rat) (saving : Rat), (∀ i, 0 ≤ mass i) →
      Duality.avg (List.finRange 156) mass = 1 → Feasible w mass saving →
      (41/250)*a+1/1000000 ≤ saving := by
  obtain ⟨w,hw,hlo,hhi,z,ok⟩ := finiteReedCover a lo hi
  refine ⟨w,hw,hlo,hhi,?_⟩
  intro mass saving prob normalized valid
  have H := expected_bound w _ true mass saving ok prob normalized valid
  rw [z] at H
  grind

theorem sparse28_distribution (mass : Fin 156 → Rat) (saving : Rat)
    (prob : ∀ i, 0 ≤ mass i) (unit : Duality.avg (List.finRange 156) mass = 1)
    (feasible : Feasible witness31 mass saving) : (1300975/10000000 : Rat) < saving :=
  Lean.Grind.Preorder.lt_of_lt_of_le sparse_seven_twentyfifths.2
    (expected_bound witness31 _ false mass saving sparse_seven_twentyfifths.1 prob unit feasible)

theorem sparse50_distribution (mass : Fin 156 → Rat) (saving : Rat)
    (prob : ∀ i, 0 ≤ mass i) (unit : Duality.avg (List.finRange 156) mass = 1)
    (feasible : Feasible witness32 mass saving) : (218108/1000000 : Rat) < saving :=
  Lean.Grind.Preorder.lt_of_lt_of_le sparse_half.2
    (expected_bound witness32 _ false mass saving sparse_half.1 prob unit feasible)
end Reed
