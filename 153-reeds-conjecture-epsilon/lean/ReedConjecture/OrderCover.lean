import ReedConjecture.OrbitBounds
namespace Reed
open Std Lean.Grind

/-- Rational breakpoints in any linear order. This also covers irrational parameters. -/
theorem full_order_cover {K : Type} [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    (embed : Rat → K) (a : K) (lo : embed (3/5) ≤ a) (hi : a ≤ embed 1) :
    ∃ w ∈ highIntervals, embed w.lo ≤ a ∧ a ≤ embed w.hi ∧
      ∀ i : Fin 156, (41/250)*w.hi+1/10^6 < orbitSaving w i := by
  have traverse {xs : List Witness} {l : Rat} (seq : chain l xs = true)
      (low : embed l ≤ a) (ne : xs ≠ []) :
      ∃ w ∈ xs, embed w.lo ≤ a ∧ a ≤ embed w.hi ∧ w.z = 41/250 := by
    induction xs generalizing l with
    | nil => contradiction
    | cons w tail ih =>
      simp [chain] at seq
      obtain ⟨⟨⟨eq,_⟩,z⟩,rest⟩ := seq
      by_cases endHere : a ≤ embed w.hi
      · exact ⟨w,.head _,eq ▸ low,endHere,z⟩
      · have nonempty : tail ≠ [] := by
          intro h
          rw [h] at rest
          simp [chain] at rest
          exact endHere (rest ▸ hi)
        obtain ⟨v,hv,lv,hv',zv⟩ := ih rest (by grind) nonempty
        exact ⟨v,.tail _ hv,lv,hv',zv⟩
  have nonempty : highIntervals ≠ [] := by intro h; have n := closedCover.1; rw [h] at n; contradiction
  obtain ⟨w,hw,low,high,z⟩ := traverse closedCover.2 lo nonempty
  refine ⟨w,hw,low,high,fun i => ?_⟩
  have h := normalized (allMargins w hw) i
  change w.z*w.hi+1/1000000 < orbitSaving w i at h
  rw [z,show (1/1000000:Rat) = 1/10^6 by decide +kernel] at h
  exact h
end Reed
