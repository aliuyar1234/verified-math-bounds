import DiffBases.ProbeEstimates
import DiffBases.ConvolutionRates

namespace DiffBases.Certificate

structure ProbeValues where
  t : ℤ
  rho : ℤ
  eta : ℤ
  factor : ℤ
  nextFactor : ℤ
  baseline : ℤ
  target : ℤ
  radius : ℤ
  low : ℤ
  near : ℤ
  bulk : ℤ
  core : ℤ
  cross : ℤ
  outer : ℤ
  coefficient : ℤ

def probeValues (i : Inputs) (b : Box) (a upperA v frac mult : ℤ) : ProbeValues :=
  let r := i.radius
  let t := r*frac/100
  let ρ := grownWidth t v
  let η := grownWidth ρ v
  let e := convolutionFactor a t ρ
  let e2 := convolutionFactor a ρ η
  let h := baselineRate i ρ e
  let target := i.residual+div (mul (4*(i.mass-1)) t) (3*unit)
  let s := max (r+t) (t*mult/100)
  let low := if i.factor==1 then min (s-ρ) (15*unit/100) else s-ρ
  let near := max 0 (concentric i a v s-a)
  let bulk := max 0 (concentric i a v (s+t)-a)
  let core := mulUp upperA (probeMaximum i b t)
  let cross := mulUp (mulUp upperA (probeTail r t v)) (max 0 (concentric i a v (r+t)-a))
  let win := if mulUp (max i.curvature i.extraCurve) (mulUp ρ ρ) < unit then min i.upper i.extra else unit
  let outer := if η<low && 0<e2 then min win (remoteRate i η e2 low) else win
  let coeff := max (divUp unit (dist i t)) (divUp (unit+divUp outer e) (dist i low))
  ⟨t,ρ,η,e,e2,h,target,s,low,near,bulk,core,cross,outer,coeff⟩

def ProbeValues.rhs (v : ProbeValues) (a h J : ℤ) :=
  v.core+v.cross+mulUp v.near (max 0 (v.bulk-h))+mulUp h (unit-a+J)

def ProbeValues.result (v : ProbeValues) (i : Inputs) (a V : ℤ) : Bool :=
  let init := v.rhs a v.baseline 0
  let half := (v.baseline+1)/2
  let rhs := if i.factor==2 && v.rho ≤ 15*unit/1000 then
    i.overlap.foldl (fun w p ↦ min w (v.rhs a half (overlapBound p a V))) init else init
  decide (rhs+mulUp v.coefficient i.deficit < v.target)

/-- Give names to the quantities in the frozen probe calculation. The
identity uses the original executable program and its exact loop order. -/
theorem probe_program (i : Inputs) (b : Box) (a upperA v frac mult : ℤ) :
    let q := probeValues i b a upperA v frac mult
    probe i b a upperA v frac mult =
      if mulUp i.curvature (mulUp q.t q.t) ≥ unit then false else
      if q.factor ≤ 0 then false else
      if q.radius ≤ q.rho || 2*(q.radius+q.t) ≥ 398*unit/1000 then false else q.result i a v := by
  dsimp only
  unfold probe ProbeValues.result ProbeValues.rhs probeValues grownWidth convolutionFactor baselineRate remoteRate probeMaximum probeTail splitFactors
  simp only [List.forIn_pure_yield_eq_foldl,add_zero]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem ProbeValues.no_contradiction (q : ProbeValues) (i : Inputs) (a v : ℤ)
    (base : q.target ≤ q.rhs a q.baseline 0 + mulUp q.coefficient i.deficit)
    (over : i.factor=2 → q.rho ≤ 15*unit/1000 → ∀ p ∈ i.overlap, q.target ≤
      q.rhs a ((q.baseline+1)/2) (overlapBound p a v) + mulUp q.coefficient i.deficit) :
    q.result i a v=false := by
  unfold result
  split_ifs with h
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    let T := q.target-mulUp q.coefficient i.deficit
    let step (w : ℤ) (p : Overlap) := min w (q.rhs a ((q.baseline+1)/2) (overlapBound p a v))
    have fold (ps : List Overlap) (w : ℤ) (hw : T ≤ w) (hm : ∀ p ∈ ps, p ∈ i.overlap) : T ≤ ps.foldl step w := by
      induction ps generalizing w with
      | nil => exact hw
      | cons p ps ih =>
        apply ih _ _ (fun k hk ↦ hm k (List.mem_cons_of_mem _ hk))
        apply le_min hw
        have hp := over h.1 h.2 p (hm p List.mem_cons_self)
        dsimp [T]; omega
    have H := fold i.overlap (q.rhs a q.baseline 0) (by dsimp [T]; omega) (fun _ hp ↦ hp)
    apply decide_eq_false
    change ¬i.overlap.foldl step (q.rhs a q.baseline 0)+_ < _
    dsimp [T] at H; omega
  · exact decide_eq_false (not_lt_of_ge base)

end DiffBases.Certificate
