import AmbidextrousSofa.Schedule
import AmbidextrousSofa.References.Affine0
import AmbidextrousSofa.References.Affine1
import AmbidextrousSofa.References.Affine2
import AmbidextrousSofa.References.Affine3
import AmbidextrousSofa.References.Affine4
import AmbidextrousSofa.References.Affine5

namespace AmbidextrousSofa.Ordered

def retainedIndex (i : Fin 44) : Fin 48 := ⟨i.val+2,by omega⟩

def referenceAt (k : Fin 6) : Reference 43 :=
  ![Plane0.reference,Plane1.reference,Plane2.reference,Plane3.reference,Plane4.reference,Plane5.reference] k

def coefficientsAt (k : Fin 6) : Reference.Coefficients 43 :=
  ![Plane0.coefficients,Plane1.coefficients,Plane2.coefficients,Plane3.coefficients,Plane4.coefficients,Plane5.coefficients] k

def intervalAt (k : Fin 6) : ℚ × ℚ :=
  ![(41/100,59/100),(17/40,23/40),(337/900,563/900),(329/900,227/400),(173/400,571/900),(361/900,539/900)] k

def Frac.rational (f : Frac) : ℚ := (f.num:ℚ)/(f.den:ℚ)
theorem Frac.cast_rational (f : Frac) : (f.rational:ℝ)=f.val := by simp [Frac.rational,Frac.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem retained_schedule : ∀ (k : Fin 6) (i : Fin 44),
    ((referenceAt k).lab i).t.rational=Schedule.si (retainedIndex i)/Schedule.co (retainedIndex i) ∧
    ((referenceAt k).lab i).n.rational=Schedule.co (retainedIndex i)/Schedule.si (retainedIndex i) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem interval_check : ∀ k : Fin 6,
    (referenceAt k).l.rational=(intervalAt k).1 ∧ (referenceAt k).r.rational=(intervalAt k).2 := by decide +kernel

theorem references_valid (k : Fin 6) : Reference.Valid (referenceAt k) := by
  fin_cases k
  · exact Plane0.valid
  · exact Plane1.valid
  · exact Plane2.valid
  · exact Plane3.valid
  · exact Plane4.valid
  · exact Plane5.valid

theorem coefficients_match (k : Fin 6) : Reference.Matches (referenceAt k) (coefficientsAt k) := by
  fin_cases k
  · exact Plane0.matching
  · exact Plane1.matching
  · exact Plane2.matching
  · exact Plane3.matching
  · exact Plane4.matching
  · exact Plane5.matching

/-- Each of the six rational planes from the certificate bounds the ordered energy
on its own interval and the 44 retained rational inclinations, for all real intercepts. -/
theorem six_planes_support (k : Fin 6) (b c : Fin 44 → ℝ) :
    (coefficientsAt k).constant.val+(∑ i, (((coefficientsAt k).left i).val*b i+
      ((coefficientsAt k).right i).val*c i)) ≤
    totalEnergy (fun i => (Schedule.si (retainedIndex i):ℝ)/Schedule.co (retainedIndex i))
      (fun i => (Schedule.co (retainedIndex i):ℝ)/Schedule.si (retainedIndex i))
      b c (intervalAt k).1 (intervalAt k).2 := by
  have he := Reference.matches_affine (references_valid k) (coefficients_match k) b c
  have ht (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule k i).1
  have hn (i) := congrArg (fun q : ℚ => (q:ℝ)) (retained_schedule k i).2
  have hl := congrArg (fun q : ℚ => (q:ℝ)) (interval_check k).1
  have hr := congrArg (fun q : ℚ => (q:ℝ)) (interval_check k).2
  simp only [Frac.cast_rational,Rat.cast_div] at ht hn hl hr
  have T : (referenceAt k).T=(fun i => (Schedule.si (retainedIndex i):ℝ)/Schedule.co (retainedIndex i)) := funext ht
  have n : (referenceAt k).n=(fun i => (Schedule.co (retainedIndex i):ℝ)/Schedule.si (retainedIndex i)) := funext hn
  rwa [T,n,hl,hr] at he

end AmbidextrousSofa.Ordered
