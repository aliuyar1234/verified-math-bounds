import DiffBases.SingleValues
import DiffBases.ProbeDomainFacts

namespace DiffBases.Certificate

structure SingleDomainFacts (i : Inputs) (b : Box) (sl : Slope) (q : SingleValues) : Prop where
  factor_pos : 0 < q.factor
  next_pos : 0 < q.nextFactor
  rs : i.radius ≤ sl.radius
  width : q.rho < sl.radius
  eta_lt : q.eta < 398*unit/1000
  shell_lt : 2*sl.radius < 398*unit/1000
  r_cost : 0 < dist i i.radius
  tail_cost : 0 < dist i q.tail
  tail_far : q.tail ≤ q.eta ∨ 0 < dist i (q.tail-q.eta)
  denominator : 0 < sl.value+b.ph-i.upper
  arc_s : arcDomain i sl.radius=true
  arc_rho : arcDomain i q.rho=true
  shells : ∀ j ∈ List.range 12, let l := shellLow sl.radius q.rho j; let u := shellHigh sl.radius q.rho j
    0 < dist i l ∧ (l ≤ q.eta ∨ 0 < dist i (l-q.eta)) ∧ arcDomain i (u+q.rho)=true

theorem single_domain_facts {i : Inputs} {b : Box} {n : ℕ} (dom : witnessDomain i b (.single n)=true) :
    ∃ sl, i.slopes[n]?=some sl ∧
      SingleDomainFacts i (b.capped i) sl (singleValues i (b.capped i) b.lowerSeed (b.varianceBound i) sl) := by
  have H := domain_box_bounds dom
  have check : (0 < b.pl && 0 ≤ b.xl && b.xl < unit && b.xh ≤ unit && arcDomain i i.radius)=true := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using H
  simp only [witnessDomain,check,Bool.not_true,Bool.false_eq_true,↓reduceIte] at dom
  cases hs : i.slopes[n]? with
  | none => simp [hs] at dom
  | some sl =>
    refine ⟨sl,rfl,?_⟩
    rw [hs] at dom
    let q := singleValues i (b.capped i) b.lowerSeed (b.varianceBound i) sl
    change (0 < q.factor && 0 < q.nextFactor && i.radius ≤ sl.radius && q.rho < sl.radius &&
      q.eta < 398*unit/1000 && 2*sl.radius < 398*unit/1000 && 0 < dist i i.radius &&
      0 < dist i q.tail && (q.tail ≤ q.eta || 0 < dist i (q.tail-q.eta)) &&
      0 < sl.value+(b.capped i).ph-i.upper && arcDomain i sl.radius && arcDomain i q.rho &&
      (List.range 12).all (fun j ↦ let l := shellLow sl.radius q.rho j; let u := shellHigh sl.radius q.rho j
        0 < dist i l && (l ≤ q.eta || 0 < dist i (l-q.eta)) && arcDomain i (u+q.rho)))=true at dom
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at dom
    obtain ⟨a,b,c,d,e,f,g,h,j,k,l,m,n⟩ := dom
    exact ⟨a,b,c,d,e,f,g,h,j,k,l,m,n⟩

theorem shell_endpoints (s ρ : ℤ) (hs : ρ ≤ s) (hρ : 0 ≤ ρ) (j : Fin 12) :
    s-ρ ≤ shellLow s ρ j ∧ shellLow s ρ j ≤ shellHigh s ρ j ∧ shellHigh s ρ j ≤ 2*s ∧
    s-ρ ≤ shellHigh s ρ j := by
  fin_cases j <;> norm_num [shellLow,shellHigh] <;> omega

end DiffBases.Certificate
