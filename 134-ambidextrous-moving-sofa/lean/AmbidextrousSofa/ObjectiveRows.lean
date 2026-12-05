import AmbidextrousSofa.RoundedMatrix

namespace AmbidextrousSofa.Radix

def negateQ (ts : QTerms) : QTerms := ts.map (fun p => (p.1,-p.2))
def scaleTerms (s : Int) (ts : List (Nat × Int)) := ts.map (fun p => (p.1,s*p.2))

theorem eval_negateQ (x : Nat → ℝ) (ts : QTerms) : qEval x (negateQ ts)= -qEval x ts := by
  induction ts with
  | nil => simp [negateQ,qEval]
  | cons p ts ih =>
    cases p
    change _+qEval x (negateQ ts)=_
    rw [ih]
    simp [qEval]
    ring

theorem eval_scaleTerms (x : Nat → ℝ) (s : Int) (ts : List (Nat × Int)) :
    intEval x (scaleTerms s ts)=(s:ℝ)*intEval x ts := by
  induction ts with
  | nil => simp [scaleTerms,intEval]
  | cons p ts ih =>
    cases p
    change _+intEval x (scaleTerms s ts)=_
    rw [ih]
    simp only [intEval,Int.cast_mul]
    ring

theorem eval_signed_objective (grid scale weight : Nat) (ts : QTerms) (x : Nat → ℝ)
    (bounds : ∀ i,-2≤x i) :
    (grid:ℝ)*scale*weight*qEval x ts ≤
      (grid:ℝ)*weight*(errorTerms scale (negateQ ts):ℝ)+
      (grid:ℝ)*intEval x (scaleTerms (-(weight:ℤ)) (roundedTerms scale (negateQ ts))) := by
  have hh := roundedTerms_bound scale (negateQ ts) true x bounds
  simp only [ite_true,eval_negateQ] at hh
  rw [eval_scaleTerms]
  push_cast
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg grid) (Nat.cast_nonneg weight))
  linarith only [he]

/-- Recover a geometric contraction after the independent rounding of the objective
and the stored right-hand threshold. All quantities are ordinary signed reals. -/
theorem signed_quantity (grid scale weight : Nat) (ts : QTerms) (x : Nat → ℝ)
    (bounds : ∀ i,-2≤x i) (origin endpoint value sign limit : ℝ)
    (form : sign*(value-(grid:ℝ)*origin)=(grid:ℝ)*qEval x ts)
    (threshold : limit ≤ (scale:ℝ)*weight*(sign*endpoint-sign*(grid:ℝ)*origin)) :
    (scale:ℝ)*weight*(sign*(value-endpoint)) ≤
      (grid:ℝ)*weight*(errorTerms scale (negateQ ts):ℝ)+
      (grid:ℝ)*intEval x (scaleTerms (-(weight:ℤ)) (roundedTerms scale (negateQ ts)))-limit := by
  have he := eval_signed_objective grid scale weight ts x bounds
  have hform := congrArg (fun y : ℝ => (scale:ℝ)*weight*y) form
  linarith only [he,threshold,hform]

theorem signed_row_instance {n : Nat} (grid scale weight : Nat) (ht : 0<scale) (hw : 0<weight)
    (ts : QTerms) (x : Nat → ℝ) (bounds : ∀ i,-2≤x i)
    (bank : Bank) (r : Record) (hn : r.bounds.length=n)
    (feasible : ∀ i : Fin r.bounds.length,(r.bounds.get i).1 ≤ (grid:ℝ)*x i.val ∧ (grid:ℝ)*x i.val ≤ (r.bounds.get i).2)
    (rows : selectedRows bank (Row.holds (fun i : Fin r.bounds.length => (grid:ℝ)*x i.val)) r.count r.blob)
    (origin value : ℝ) (form : (r.sign:ℝ)*(value-(grid:ℝ)*origin)=(grid:ℝ)*qEval x ts)
    (threshold : (r.limit:ℝ) ≤ (scale:ℝ)*weight*(r.sign*(r.endpoint:ℝ)-r.sign*(grid:ℝ)*origin))
    (indices : ∀ t ∈ scaleTerms (-(weight:ℤ)) (roundedTerms scale (negateQ ts)), t.1<n)
    (obj : r.objective=sparseRow ((grid:ℤ)*weight*errorTerms scale (negateQ ts))
      (scaleTerms (-(weight:ℤ)) (roundedTerms scale (negateQ ts)))) :
    RowInstance bank r ((r.sign:ℝ)*(value-r.endpoint)) := by
  let terms := scaleTerms (-(weight:ℤ)) (roundedTerms scale (negateQ ts))
  let cap := (grid:ℤ)*weight*errorTerms scale (negateQ ts)
  have ix : ∀ t ∈ terms,t.1<r.bounds.length := hn ▸ indices
  obtain ⟨f,hf,hc,he⟩ := sparseRow_represents terms cap (fun i : Fin r.bounds.length => (grid:ℝ)*x i.val) ix
  refine ⟨_,f,(scale:ℝ)*weight,mul_pos (by exact_mod_cast ht) (by exact_mod_cast hw),feasible,rows,?_,?_,?_⟩
  · rw [obj]
    exact hf
  · rw [obj]
    exact hc
  · rw [obj,sparseRow_rhs,he,termValue_scaled _ _ _ ix]
    push_cast
    exact signed_quantity grid scale weight ts x bounds origin r.endpoint value r.sign r.limit form threshold

theorem terminal_instance (bank : Bank) (r : Record) (x : Fin r.bounds.length → ℝ)
    (bounds : ∀ i,(r.bounds.get i).1 ≤ x i ∧ x i ≤ (r.bounds.get i).2)
    (rows : selectedRows bank (Row.holds x) r.count r.blob)
    (zero : r.objective=⟨0,0,0⟩) (limit : r.limit≤ -1) : RowInstance bank r 1 := by
  refine ⟨x,fun _ => 0,1,by norm_num,bounds,rows,?_,?_,?_⟩
  · rw [zero]
    have hh (n : Nat) : repr n (fun _ => 0)=0 := by
      induction n with
      | zero => rfl
      | succ k ih => simp [repr,ih]
    exact hh _
  · rw [zero]
    simp
  · rw [zero]
    simp only [Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,one_mul,zero_sub]
    exact_mod_cast (by omega : (1:ℤ) ≤ -r.limit)

end AmbidextrousSofa.Radix
