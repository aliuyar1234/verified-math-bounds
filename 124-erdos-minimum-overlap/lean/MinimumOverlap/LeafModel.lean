import MinimumOverlap.SourceCuts
import MinimumOverlap.WeightedGrid
import MinimumOverlap.Deficit

open MeasureTheory Set
namespace MinimumOverlap.Certificate.Forms
open MinimumOverlap.Certificate.Dual
noncomputable section

/-- Integer coefficients of the dual polynomial after clearing denominators. -/
structure Model where
  n : ℕ
  lag : Array ℤ
  diagonal : Array ℤ
  square : ℤ
  linear : ℤ
  energy : ℤ
  trace : ℤ
  balance : Terms
  cuts : List Cut
  phase0 : ℤ
  phase1 : ℤ
  phase2 : ℤ

def Model.z (i : ℕ) := coord (i+2)
def momentWeight (n i : ℕ) : ℤ := -2*(2*(i:ℤ)+1-n)
def sumZ (n : ℕ) : Terms := List.ofFn (fun i : Fin (n+1) => (i.val+2,(1:ℤ)))
def hTerms (n : ℕ) : Terms := List.ofFn (fun i : Fin (n+1) => (i.val+2,momentWeight n i))

def wrappedTerm (n i : ℕ) : Terms := Model.z i ++ if i=0 then Model.z n else []

def Model.objective (m : Model) : Form := (List.ofFn (fun i : Fin (m.n+1) => List.ofFn (fun k : Fin (m.n+1) =>
  (⟨m.lag[m.n+k.val-i.val]?.getD 0,cellForm m.n i false,cellForm m.n k true⟩ : Product)))).flatten

def Model.diagForm (m : Model) : Form := List.ofFn (fun i : Fin (m.n+1) =>
  ⟨-m.diagonal[i.val]?.getD 0,cellForm m.n i false,cellForm m.n i true⟩)

def Model.wrapForm (m : Model) : Form := List.ofFn (fun i : Fin m.n => ⟨m.energy,wrappedTerm m.n i,wrappedTerm m.n i⟩)
def Model.traceForm (m : Model) : Form := List.ofFn (fun i : Fin (m.n+1) => ⟨-m.trace,Model.z i,Model.z i⟩)
def Model.cutForm (m : Model) : Form := (m.cuts.map (Cut.form m.n)).flatten

def Model.offset (m : Model) : Form := [⟨m.phase0,unitTerm,unitTerm⟩,⟨m.phase1,unitTerm,coord 1⟩,⟨m.phase2,coord 1,coord 1⟩]

def Model.remainder (m : Model) : Form := m.objective ++ m.diagForm ++ m.wrapForm ++ m.traceForm ++
  [⟨m.square,hTerms m.n,hTerms m.n⟩,⟨-m.linear,unitTerm,hTerms m.n⟩,⟨1,sumZ m.n,m.balance⟩] ++
  scaleForm (-1) m.cutForm ++ scaleForm (-1) m.offset

private theorem cutList_value (n : ℕ) (cs : List Cut) (v : ℕ → ℝ) :
    value (cs.map (Cut.form n)).flatten v = (cs.map (fun c => value (c.form n) v)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [List.map_cons,List.flatten_cons,value_append] using congrArg (value (c.form n) v + ·) ih

private theorem valu_co (i : ℕ) (c : ℤ) (v : ℕ → ℝ) : Terms.eval (coord i c) v = c*v i := by simp [Terms.eval,coord]

theorem value_grid (m : Model) (u : ℝ) (Z : ℕ → ℝ) :
    value m.objective (aug u Z) = ∑ i : Fin (m.n+1), ∑ k : Fin (m.n+1),
      (m.lag[m.n+k.val-i.val]?.getD 0:ℝ) * (2*(capacity m.n i u + Z i))*(2*(capacity m.n k u-Z k)) := by
  simp only [Model.objective,value,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,cell_value,side,Bool.false_eq_true,ite_true,ite_false,Int.cast_one,Int.cast_neg,neg_one_mul,one_mul,sub_eq_add_neg]

private theorem value_diag (m : Model) (u : ℝ) (Z : ℕ → ℝ) :
    value m.diagForm (aug u Z) = -4*∑ i : Fin (m.n+1), (m.diagonal[i.val]?.getD 0:ℝ)*((capacity m.n i u)^2-(Z i)^2) := by
  simp only [Model.diagForm,value,List.map_ofFn,List.sum_ofFn,Function.comp_apply,cell_value,Finset.mul_sum,Int.cast_neg]
  apply Finset.sum_congr rfl; intro i _; simp [side]; ring

private theorem value_wrap (m : Model) (u : ℝ) (Z : ℕ → ℝ) :
    value m.wrapForm (aug u Z) = m.energy*∑ i : Fin m.n, (Z i + if i.val=0 then Z m.n else 0)^2 := by
  simp only [Model.wrapForm,value,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.mul_sum,wrappedTerm,Terms.eval_append,Model.z,valu_co]
  apply Finset.sum_congr rfl; intro i _; split <;> simp [aug,Terms.eval,pow_two,coord,mul_assoc]

private theorem value_trace (m : Model) (u : ℝ) (Z : ℕ → ℝ) :
    value m.traceForm (aug u Z) = -m.trace*∑ i : Fin (m.n+1), (Z i)^2 := by
  simp only [Model.traceForm,value,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Model.z,valu_co,aug,Finset.mul_sum,Int.cast_neg,Int.cast_one,one_mul,pow_two,mul_assoc]

private theorem value_h (n : ℕ) (u : ℝ) (Z : ℕ → ℝ) :
    Terms.eval (hTerms n) (aug u Z) = ∑ i ∈ Finset.range (n+1), (momentWeight n i:ℝ)*Z i := by
  simp only [hTerms,Terms.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply,aug]; exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (momentWeight n i:ℝ)*Z i) (n+1)

private theorem value_balance (n : ℕ) (u : ℝ) (Z : ℕ → ℝ) :
    Terms.eval (sumZ n) (aug u Z) = ∑ i ∈ Finset.range (n+1), Z i := by
  simp only [sumZ,Terms.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply,aug,Int.cast_one,one_mul]; exact Fin.sum_univ_eq_sum_range Z (n+1)

def Model.offsetValue (m : Model) (u : ℝ) := (m.phase0:ℝ) + m.phase1*(u-1/2) + m.phase2*(u-1/2)^2

/-- Pointwise dual inequality before taking expectations. -/
theorem model_pointwise (m : Model) (hn : 0<m.n) (u : ℝ) (hu : u ∈ Icc 0 1) (Z : ℕ → ℝ)
    (bounds : ∀ i, |Z i| ≤ capacity m.n i u) (balance : (∑ i ∈ Finset.range (m.n+1), Z i)=0)
    (ps : 0 ≤ value m.remainder (aug u Z)) :
    let h := ∑ i ∈ Finset.range (m.n+1), (momentWeight m.n i:ℝ)*Z i
    let D := ∑ i : Fin (m.n+1), (m.diagonal[i.val]?.getD 0:ℝ)*((capacity m.n i u)^2-(Z i)^2)
    let E := ∑ i : Fin m.n, (Z i + if i.val=0 then Z m.n else 0)^2
    let T := ∑ i : Fin (m.n+1), (Z i)^2
    m.offsetValue u + 4*D + m.trace*T - m.square*h^2 + m.linear*h - m.energy*E ≤ value m.objective (aug u Z) := by
  dsimp only
  have cuts : 0 ≤ value m.cutForm (aug u Z) := by
    rw [Model.cutForm,cutList_value]; apply List.sum_nonneg; intro v hv; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    exact cut_nonnegative _ hn c Z u hu bounds
  have off : value m.offset (aug u Z) = m.offsetValue u := by
    simp [Model.offset,Model.offsetValue,value,unitTerm,valu_co,aug]; ring
  simp only [Model.remainder,value_append,value_diag,value_wrap,value_trace,scale_value,off] at ps
  have triple (a b c : Product) (v : ℕ → ℝ) : value [a,b,c] v = a.weight*a.left.eval v*a.right.eval v + b.weight*b.left.eval v*b.right.eval v + c.weight*c.left.eval v*c.right.eval v := by simp [value]; ring
  rw [triple] at ps
  simp only [value_h,value_balance,balance,unitTerm,valu_co,aug,Int.cast_one,Int.cast_neg,mul_one,mul_zero,zero_mul,add_zero] at ps
  linarith

end
end MinimumOverlap.Certificate.Forms
