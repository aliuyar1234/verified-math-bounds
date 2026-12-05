import AmbidextrousSofa.AreaMatrix

namespace AmbidextrousSofa.Radix

structure Affine where
  constant : ℚ
  terms : QTerms

namespace Affine
def cn (x : ℚ) : Affine := ⟨x,[]⟩
def var (j : Nat) : Affine := ⟨0,[(j,1)]⟩
def plus (a b : Affine) : Affine := ⟨a.constant+b.constant,a.terms++b.terms⟩
def mult (k : ℚ) (a : Affine) : Affine := ⟨k*a.constant,a.terms.map (fun p => (p.1,k*p.2))⟩
def sub (a b : Affine) := a.plus (b.mult (-1))
noncomputable def val (x : Nat → ℝ) (a : Affine) := (a.constant:ℝ)+qEval x a.terms

@[simp] theorem eval_cn (x : Nat → ℝ) (k : ℚ) : (cn k).val x=(k:ℝ) := by simp [cn,val,qEval]
@[simp] theorem eval_var (x : Nat → ℝ) (j : Nat) : (var j).val x=x j := by simp [var,val,qEval]
@[simp] theorem eval_plus (x : Nat → ℝ) (a b : Affine) : (a.plus b).val x=a.val x+b.val x := by
  simp only [plus,val,qEval_append,Rat.cast_add]
  ring

private theorem scale_qeval (x : Nat → ℝ) (k : ℚ) (ts : QTerms) :
    qEval x (ts.map (fun p => (p.1,k*p.2)))=(k:ℝ)*qEval x ts := by
  induction ts with
  | nil => simp [qEval]
  | cons p ts ih =>
    cases p
    simp only [List.map_cons,qEval,Rat.cast_mul,ih]
    ring

@[simp] theorem eval_mult (x : Nat → ℝ) (k : ℚ) (a : Affine) : (a.mult k).val x=(k:ℝ)*a.val x := by
  simp only [mult,val,Rat.cast_mul,scale_qeval]
  ring
@[simp] theorem eval_sub (x : Nat → ℝ) (a b : Affine) : (a.sub b).val x=a.val x-b.val x := by
  simp [sub,sub_eq_add_neg]

def accumulate (j : Nat) (q : ℚ) : QTerms → QTerms
  | [] => [(j,q)]
  | (k,r)::xs => if j=k then (k,q+r)::xs else (k,r)::accumulate j q xs

def combine : QTerms → QTerms
  | [] => []
  | (j,q)::ts => accumulate j q (combine ts)

theorem eval_accumulate (x : Nat → ℝ) (j : Nat) (q : ℚ) (ts : QTerms) :
    qEval x (accumulate j q ts)=(q:ℝ)*x j+qEval x ts := by
  induction ts with
  | nil => simp [accumulate,qEval]
  | cons head ts ih =>
    rcases head with ⟨k,r⟩
    by_cases h : j=k <;> simp [h,accumulate,qEval,ih] <;> ring

theorem eval_combine (x : Nat → ℝ) (ts : QTerms) : qEval x (combine ts)=qEval x ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => cases p;simp [combine,qEval,eval_accumulate,ih]

theorem indices_accumulate {n j : Nat} {q : ℚ} {ts : QTerms} (hj : j<n) (ht : ∀ t ∈ ts,t.1<n) :
    ∀ t ∈ accumulate j q ts,t.1<n := by
  induction ts with
  | nil => simpa [accumulate] using hj
  | cons p ts ih =>
    rcases p with ⟨k,r⟩
    have hk := ht (k,r) (by simp)
    have htail (t) (h : t ∈ ts) := ht t (List.mem_cons_of_mem _ h)
    intro t h
    by_cases he : j=k
    · simp only [accumulate,ite_eq_left he,List.mem_cons] at h
      rcases h with rfl | h
      · exact hk
      · exact htail t h
    · simp only [accumulate,ite_eq_right he,List.mem_cons] at h
      rcases h with rfl | h
      · exact hk
      · exact ih htail _ h

theorem indices_combine {n} (ts : QTerms) (h : ∀ t ∈ ts,t.1<n) : ∀ t ∈ combine ts,t.1<n := by
  induction ts with
  | nil => simp [combine]
  | cons p ts ih =>
    rcases p with ⟨k,r⟩
    exact indices_accumulate (h (k,r) (by simp)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

def inRange (a : Affine) (d : Nat) := a.terms.all (fun t => t.1<d)
def row (grid scale : Nat) (signed : Bool) (a : Affine) :=
  roundedRow grid scale signed (combine a.terms) (-a.constant)

theorem row_holds {d : Nat} (grid scale : Nat) (signed : Bool) (a : Affine)
    (x : Nat → ℝ) (lower : ∀ i,(if signed then (-2:ℝ) else 0)≤x i)
    (rg : a.inRange d=true) (ok : a.val x ≤ 0) :
    (a.row grid scale signed).holds (fun i : Fin d => (grid:ℝ)*x i.val) := by
  apply roundedRow_holds _ _ _ _ _ x lower (indices_combine a.terms (fun t ht => of_decide_eq_true (List.all_eq_true.mp rg t ht)))
  rw [eval_combine,Rat.cast_neg]
  unfold val at ok
  linarith

end Affine
end AmbidextrousSofa.Radix
