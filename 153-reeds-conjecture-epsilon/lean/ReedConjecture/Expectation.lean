import ReedConjecture.OrbitBounds
import ReedConjecture.Duality
namespace Reed
open Lanes Duality

def projection (p : Packed) (i : Fin 156) : Rat := (p.integer i:Rat)/p.denominator

/-- Average row value under a uniform relabelling of a specified six-vertex graph. -/
def rowAverage (w : Witness) (r : Row) (i : Fin 156) : Rat :=
  (projection r.base i + r.cost.eval w.lo w.hi w.z*projection r.anchor i +
    (1-w.lo)*projection r.clique i)/720

def multiplier (q : Row × Nat) : Rat := (if q.1.offer then (1:Rat) else -1)*q.2/10^10

private theorem regroup (w : Witness) (rs : List (Row × Nat)) (i : Fin 156) :
    let pieces := rs.flatMap (fun (r,m) =>
      let k : Rat := (if r.offer then (1:Rat) else -1)*m*w.unit
      [(r.base,k/r.base.denominator),(r.anchor,k*r.cost.eval w.lo w.hi w.z/r.anchor.denominator),
       (r.clique,k*(1-w.lo)/r.clique.denominator)])
    avg pieces (fun (p,k) => k*(p.integer i:Rat)) =
      (w.unit:Rat)*10^10*720*avg rs (fun q => multiplier q*rowAverage w q.1 i) := by
  induction rs with
  | nil => simp only [List.flatMap_nil,avg]; grind
  | cons q qs ih =>
    obtain ⟨r,m⟩ := q
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,avg]
    dsimp only at ih
    rw [ih]
    simp only [rowAverage,projection,multiplier,Rat.div_def]
    grind

private theorem castNumerator (ts : List (Packed × Rat)) (i : Fin 156)
    (integral : ∀ q ∈ ts, q.2.den = 1) :
    (linear (ts.map (fun (p,k) => (p,k.num))) i:Rat) = avg ts (fun (p,k) => k*(p.integer i:Rat)) := by
  induction ts with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨p,k⟩ := q
    have eq : (k.num:Rat) = k := Rat.ext rfl (by simpa using (integral (p,k) (.head _)).symm)
    have h := ih (fun q hq => integral q (.tail _ hq))
    simp only [List.map_cons,linear,sumI,List.foldr_cons,Rat.intCast_add,Rat.intCast_mul,avg] at h ⊢
    rw [eq,h]

theorem orbitSaving_expansion {w : Witness} {target : Rat} {strict : Bool}
    (ok : checkCoefficients orbitSizes w target strict = true) (i : Fin 156) :
    orbitSaving w i = avg w.rows (fun q => multiplier q*rowAverage w q.1 i) := by
  obtain ⟨nz,_,_,ints,_⟩ := accepted_of_check _ _ _ _ ok
  have intAll : ∀ q ∈ scaledTerms w, q.2.den = 1 := by
    intro q hq
    exact beq_iff_eq.mp (List.all_eq_true.mp ints _ hq)
  have heq := castNumerator (scaledTerms w) i intAll
  have hh := regroup w w.rows i
  change avg (scaledTerms w) _ = _ at hh
  have pos : 0 < (w.unit:Rat) := Rat.natCast_pos.mpr (by omega)
  unfold orbitSaving scaledNumerator
  rw [heq,hh,Rat.mul_comm ((w.unit:Rat)*10^10*720)]
  exact Rat.mul_div_cancel (by grind)

theorem expected_bound (w : Witness) (t : Rat) (strict : Bool) (mass : Fin 156 → Rat) (saving : Rat)
    (ok : checkCoefficients orbitSizes w t strict = true)
    (prob : ∀ i, 0 ≤ mass i) (unit : avg (List.finRange 156) mass = 1)
    (valid : ∀ q ∈ w.rows, if q.1.offer then
        avg (List.finRange 156) (fun i => mass i*rowAverage w q.1 i) ≤ saving
      else 0 ≤ avg (List.finRange 156) (fun i => mass i*rowAverage w q.1 i)) :
    t ≤ saving := by
  let G := List.finRange 156
  let weight := fun (q : Row × Nat) => if q.1.offer then (q.2:Rat)/10^10 else 0
  have total : avg w.rows weight = 1 := by
    have verified := (accepted_of_check _ _ _ _ ok).2.1
    have helper (rs : List (Row × Nat)) :
        avg rs weight = (((rs.map (fun (r,m) => if r.offer then m else 0)).sum:Nat):Rat)/10^10 := by
      induction rs with
      | nil => simp [avg]; grind
      | cons q qs ih =>
        obtain ⟨r,m⟩ := q
        simp only [avg,List.map_cons,List.sum_cons,ih,Rat.natCast_add]
        dsimp only [weight]
        cases r.offer <;> simp <;> grind
    rw [helper,show (w.rows.map (fun (r,m) => if r.offer then m else 0)).sum = 10^10 from verified]
    decide +kernel
  have rows : avg w.rows (fun q => multiplier q*avg G (fun i => mass i*rowAverage w q.1 i)) ≤
      avg w.rows (fun q => saving*weight q) := by
    apply avg_mono
    intro q hq
    have al := valid q hq
    have nonneg : 0 ≤ (q.2:Rat) := Rat.natCast_nonneg
    by_cases obj : q.1.offer = true
    · simp [obj,multiplier,weight] at al ⊢
      have := Rat.mul_nonneg nonneg (show 0 ≤ saving-avg G (fun i => mass i*rowAverage w q.1 i) by change avg G (fun i => mass i*rowAverage w q.1 i) ≤ saving at al; grind)
      grind
    · have off : q.1.offer = false := by cases h : q.1.offer <;> simp_all
      simp [off,multiplier,weight] at al ⊢
      have := Rat.mul_nonneg nonneg al
      grind
  have eq : avg G (fun i => mass i*orbitSaving w i) =
      avg w.rows (fun q => multiplier q*avg G (fun i => mass i*rowAverage w q.1 i)) := by
    calc
      _ = avg G (fun i => avg w.rows (fun q => multiplier q*(mass i*rowAverage w q.1 i))) := by
        apply avg_congr
        intro i _
        rw [orbitSaving_expansion ok,←avg_mul]
        apply avg_congr
        intros
        grind
      _ = _ := by
        rw [exchange]
        apply avg_congr
        intros
        rw [avg_mul]
  have low : t ≤ avg G (fun i => mass i*orbitSaving w i) := by
    have le := avg_mono G (fun i => t*mass i) _ (fun i _ => by
      have norm := normalized ok i
      have hh : t ≤ orbitSaving w i := by cases strict <;> simp_all <;> grind
      have := Rat.mul_nonneg (prob i) (show 0 ≤ orbitSaving w i-t by grind)
      show t*mass i ≤ mass i*orbitSaving w i
      grind)
    rw [avg_mul,unit] at le
    simpa using le
  rw [eq] at low
  rw [avg_mul,total] at rows
  grind
end Reed
