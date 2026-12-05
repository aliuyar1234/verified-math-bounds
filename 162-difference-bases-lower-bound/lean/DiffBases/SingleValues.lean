import DiffBases.SingleRounding
import DiffBases.ConvolutionRates
import DiffBases.ShellCover

namespace DiffBases.Certificate

def singleFar (i : Inputs) (win η e2 z : ℤ) := if z ≤ η then win else min win (remoteRate i η e2 z)
def transitionHeight (s u ρ : ℤ) := unit-div (mul (max 0 (s-u)) (max 0 (s-u))) (mulUp ρ ρ)

def shellCoefficient (i : Inputs) (s ρ η e e2 win a j : ℤ) :=
  let l := if j<6 then s-ρ+ρ*j/6 else s+s*(j-6)/6
  let u := if j<6 then s-ρ+(ρ*(j+1)+5)/6 else s+(s*(j-5)+5)/6
  let cap := min (singleFar i win η e2 l)
    (mulUp (transitionHeight s u ρ) (min (arc i ρ) (max 0 (arc i (u+ρ)-a))))
  let spill := divUp cap e
  let dl := dist i l
  let r2 := mul i.radius i.radius
  let ar := divUp unit (dist i i.radius)
  min (divUp (min unit (divUp (mulUp u u) r2)+spill) dl) (ar+divUp spill dl)

structure SingleValues where
  rho : ℤ
  eta : ℤ
  factor : ℤ
  nextFactor : ℤ
  baseline : ℤ
  base : ℤ
  win : ℤ
  tail : ℤ
  coefficient : ℤ
  credit : ℤ
  near : ℤ

def singleValues (i : Inputs) (b : Box) (a v : ℤ) (sl : Slope) : SingleValues :=
  let r := i.radius
  let s := sl.radius
  let ρ := grownWidth r v
  let η := grownWidth ρ v
  let e := convolutionFactor a r ρ
  let e2 := convolutionFactor a ρ η
  let V := innerCredit i b a
  let h := baselineRate i ρ e
  let base := min h b.ph
  let win := if mulUp i.curvature (mulUp ρ ρ)<unit then i.upper else unit
  let tail := if i.factor==1 then min (2*s) (15*unit/100) else 2*s
  let initial := max (divUp unit (dist i r)) (divUp (unit+divUp (singleFar i win η e2 tail) e) (dist i tail))
  let coef := (List.range 12).foldl (fun (w : ℤ) (j : ℕ) ↦ max w (shellCoefficient i s ρ η e e2 win a j)) initial
  let cross := divUp (mulUp sl.value i.upper+V) (sl.value+b.ph-i.upper)
  let near := min (concentric i a v s) cross
  ⟨ρ,η,e,e2,h,base,win,tail,coef,V,near⟩

def SingleValues.rhs (q : SingleValues) (i : Inputs) (b : Box) (h J : ℤ) :=
  h+mulUp (b.ph-h) q.near+mulUp h J+mulUp i.deficit q.coefficient-q.credit

def SingleValues.result (q : SingleValues) (i : Inputs) (b : Box) (a v : ℤ) :=
  let init := q.base+mulUp (b.ph-q.base) q.near+mulUp i.deficit q.coefficient-q.credit
  let half := (q.baseline+1)/2
  let rhs := if i.factor==2 && q.rho ≤ 15*unit/1000 && half ≤ b.ph then
    i.overlap.foldl (fun w p ↦ min w (q.rhs i b half (overlapBound p a v))) init else init
  decide (rhs < i.target)

theorem SingleValues.no_contradiction (q : SingleValues) (i : Inputs) (b : Box) (a v : ℤ)
    (base : i.target ≤ q.base+mulUp (b.ph-q.base) q.near+mulUp i.deficit q.coefficient-q.credit)
    (over : i.factor=2 → q.rho ≤ 15*unit/1000 → (q.baseline+1)/2 ≤ b.ph → ∀ p ∈ i.overlap,
      i.target ≤ q.rhs i b ((q.baseline+1)/2) (overlapBound p a v)) : q.result i b a v=false := by
  unfold result
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    let step (w : ℤ) (p : Overlap) := min w (q.rhs i b ((q.baseline+1)/2) (overlapBound p a v))
    have fold (ps : List Overlap) (w : ℤ) (hw : i.target ≤ w) (hm : ∀ p ∈ ps, p ∈ i.overlap) : i.target ≤ ps.foldl step w := by
      induction ps generalizing w with
      | nil => exact hw
      | cons p ps ih =>
        exact ih _ (le_min hw (over h.1.1 h.1.2 h.2 p (hm p List.mem_cons_self))) (fun k hk ↦ hm k (List.mem_cons_of_mem _ hk))
    exact decide_eq_false (not_lt_of_ge (fold _ _ base (fun _ hp ↦ hp)))
  · exact decide_eq_false (not_lt_of_ge base)

end DiffBases.Certificate
