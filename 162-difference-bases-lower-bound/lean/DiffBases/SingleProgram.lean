import DiffBases.SingleValues

namespace DiffBases.Certificate

private theorem final_comparison (guard overlap : Bool) (x y limit : ℤ) :
    (if guard then pure false else if overlap then pure (decide (x < limit)) else pure (decide (y < limit)) : Id Bool).run =
    if guard then false else decide ((if overlap then x else y) < limit) := by
  cases guard <;> cases overlap <;> rfl

attribute [local irreducible] List.foldl mul mulUp div divUp sqrtUp credit arc dist concentric overlapBound
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem single_program (i : Inputs) (b : Box) (a v : ℤ) (sl : Slope) :
    let q := singleValues i b a v sl
    single i b a v sl = if min q.factor q.nextFactor ≤ 0 || sl.radius ≤ q.rho then false else q.result i b a v := by
  let q := singleValues i b a v sl
  let half := (q.baseline+1)/2
  let start := q.base+mulUp (b.ph-q.base) q.near+mulUp i.deficit q.coefficient-q.credit
  let best := i.overlap.foldl (fun w p ↦ min w (q.rhs i b half (overlapBound p a v))) start
  let gate := min q.factor q.nextFactor ≤ 0 || sl.radius ≤ q.rho
  let useOverlap := i.factor==2 && q.rho ≤ 15*unit/1000 && half ≤ b.ph
  have H := final_comparison gate useOverlap best start i.target
  simp only [single,SingleValues.result,SingleValues.rhs,singleValues,grownWidth,convolutionFactor,baselineRate,
    innerCredit,spreadValue,shellCoefficient,singleFar,remoteRate,transitionHeight,List.forIn_pure_yield_eq_foldl,pure_bind,
    q,half,start,best,gate,useOverlap] at H ⊢
  exact H

end DiffBases.Certificate
