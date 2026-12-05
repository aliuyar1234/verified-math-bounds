import DiffBases.ProbeProgram
import DiffBases.SimpleLeaves

namespace DiffBases.Certificate

def Box.lowerSeed (b : Box) := div b.pl (unit-b.xl)
def Box.capped (b : Box) (i : Inputs) : Box := {b with ph := min b.ph (peak i)}
def Box.upperSeed (b : Box) (i : Inputs) :=
  if b.xh<unit then min (arc i i.radius) (divUp (b.capped i).ph (unit-b.xh)) else arc i i.radius
def Box.varianceBound (b : Box) (i : Inputs) := mulUp (mulUp i.radius i.radius) b.xh

structure ProbeDomainFacts (i : Inputs) (q : ProbeValues) : Prop where
  t_pos : 0 < q.t
  t_sq : 0 < mul q.t q.t
  factor_pos : 0 < q.factor
  rho_lt : q.rho < q.radius
  eta_lt : q.eta < 398*unit/1000
  shell_lt : 2*(q.radius+q.t) < 398*unit/1000
  t_cost : 0 < dist i q.t
  low_cost : 0 < dist i q.low
  far_cost : q.nextFactor ≤ 0 ∨ q.low ≤ q.eta ∨ 0 < dist i (q.low-q.eta)
  arc_radius : arcDomain i q.radius=true
  arc_bulk : arcDomain i (q.radius+q.t)=true
  arc_cross : arcDomain i (i.radius+q.t)=true
  arc_t : arcDomain i q.t=true
  tail : ∀ j ∈ splitFactors, let g := i.radius*j/20; 0 < g ∧ g ≤ i.radius ∧ 0 < mul g g

theorem probe_domain_facts {i : Inputs} {b : Box} {frac mult : ℤ}
    (dom : witnessDomain i b (.probe frac mult)=true) :
    ProbeDomainFacts i (probeValues i (b.capped i) b.lowerSeed (b.upperSeed i) (b.varianceBound i) frac mult) := by
  have H := domain_box_bounds dom
  have check : (0 < b.pl && 0 ≤ b.xl && b.xl < unit && b.xh ≤ unit && arcDomain i i.radius)=true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using H
  let q := probeValues i (b.capped i) b.lowerSeed (b.upperSeed i) (b.varianceBound i) frac mult
  simp only [witnessDomain,check,Bool.not_true,Bool.false_eq_true,↓reduceIte] at dom
  change (0 < q.t && 0 < mul q.t q.t && 0 < q.factor && q.rho < q.radius && q.eta < 398*unit/1000 &&
    2*(q.radius+q.t) < 398*unit/1000 && 0 < dist i q.t && 0 < dist i q.low &&
    (q.nextFactor ≤ 0 || (q.low ≤ q.eta || 0 < dist i (q.low-q.eta))) && arcDomain i q.radius &&
    arcDomain i (q.radius+q.t) && arcDomain i (i.radius+q.t) && arcDomain i q.t &&
    splitFactors.all (fun j ↦ let g := i.radius*j/20; 0 < g && g ≤ i.radius && 0 < mul g g))=true at dom
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at dom
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩ := dom
  exact ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o⟩

end DiffBases.Certificate
