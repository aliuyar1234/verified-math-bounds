import AmbidextrousSofa.CoreForms
import AmbidextrousSofa.ObjectiveRows
import AmbidextrousSofa.Registry
import AmbidextrousSofa.CoreVariableBox

namespace AmbidextrousSofa.Radix
open IntegerChecks

def coreObjectiveTerms (f : Affine) :=
  scaleTerms (-100000000) (roundedTerms 100000000000 (negateQ (Affine.combine f.terms)))
def coreObjectiveRhs (f : Affine) : Int := ⌈100000000000*f.constant⌉*100000000*1000000
def coreObjective (f : Affine) : Row := sparseRow (coreObjectiveRhs f) (coreObjectiveTerms f)

/-- On nonnegative columns the ceiling of every objective coefficient is a valid
upper coefficient. The fixed-point affine constant is rounded independently. -/
theorem coreObjective_upper (f : Affine) (x : Nat → ℝ) (hu : ∀ i,0≤x i) :
    100000000000*100000000*1000000*f.val x ≤
      (coreObjectiveRhs f:ℝ)+1000000*intEval x (coreObjectiveTerms f) := by
  let ts := Affine.combine f.terms
  have hh := roundedTerms_bound 100000000000 (negateQ ts) false x hu
  simp only [Bool.false_eq_true,ite_false,add_zero,eval_negateQ] at hh
  have H := Int.le_ceil ((100000000000:ℚ)*f.constant)
  have hc : (100000000000:ℝ)*(f.constant:ℝ) ≤ (⌈100000000000*f.constant⌉:ℝ) := by exact_mod_cast H
  rw [coreObjectiveTerms,eval_scaleTerms,coreObjectiveRhs,Affine.val]
  change intEval x (roundedTerms 100000000000 (negateQ (Affine.combine f.terms))) ≤
    (100000000000:ℝ)* -qEval x (Affine.combine f.terms) at hh
  rw [Affine.eval_combine] at hh
  push_cast
  linarith only [hh,hc]

def coreDataBox := List.ofFn (fun i : Fin 177 => coreBounds i.val)

def coreQuery (r : Record) :=
  let f := ((coreForms.getD r.form (.cn 0)).mult r.sign)
  r.objective.agrees (coreObjective f) && decide (r.limit≤r.sign*r.endpoint*100000000000*100000000) &&
    (coreObjectiveTerms f).all (fun t => t.1<177)

noncomputable def coreValues (x : Nat → ℝ) (i : Nat) := (1000000:ℝ)*(coreForms.getD i (.cn 0)).val x

private theorem fixed_length : coreDataBox.length=177 := by exact List.length_ofFn

private theorem box_physical (x : Nat → ℝ) (bounds : ∀ i : Fin 177, (coreBounds i.val).1 ≤ (1000000:ℝ)*x i.val ∧
    (1000000:ℝ)*x i.val ≤ (coreBounds i.val).2) (bs : List (Int × Int)) (eq : bs=coreDataBox) :
    ∀ i : Fin bs.length, (bs.get i).1 ≤ (1000000:ℝ)*x i.val ∧ (1000000:ℝ)*x i.val ≤ (bs.get i).2 := by
  subst bs
  intro i
  have eq : coreDataBox.get i=coreBounds i.val := List.get_ofFn (fun j : Fin 177 => coreBounds j.val) i
  rw [eq]
  exact bounds ⟨i.val,fixed_length ▸ i.isLt⟩

private theorem select_physical {a d n blob : Nat} (h : a=d) (x : Nat → ℝ)
    (hr : selectedRows rows (Row.holds (fun i : Fin d => 1000000*x i.val)) n blob) :
    selectedRows rows (Row.holds (fun i : Fin a => 1000000*x i.val)) n blob := by
  subst a
  exact hr

theorem core_contraction (x : Nat → ℝ) (nonneg : ∀ i,0≤x i)
    (bounds : ∀ i : Fin 177, (coreBounds i.val).1 ≤ (1000000:ℝ)*x i.val ∧ (1000000:ℝ)*x i.val ≤ (coreBounds i.val).2)
    (r : Checked rows) (hb : r.data.bounds=coreDataBox)
    (hr : selectedRows rows (Row.holds (fun i : Fin 177 => 1000000*x i.val)) r.data.count r.data.blob)
    (hq : coreQuery r.data=true) :
    (r.data.sign:ℝ)*(coreValues x r.data.form-r.data.endpoint) ≤ 0 := by
  apply r.bound
  let f := (coreForms.getD r.data.form (.cn 0)).mult r.data.sign
  have n : r.data.bounds.length=177 := hb ▸ fixed_length
  obtain ⟨⟨he,hl⟩,hi⟩ := by simpa only [coreQuery,Bool.and_eq_true,decide_eq_true_eq] using hq
  have ob : r.data.objective=coreObjective f := Row.eq_of_agrees he
  have ix : ∀ t ∈ coreObjectiveTerms f,t.1<r.data.bounds.length := by
    intro t ht
    rw [n]
    exact of_decide_eq_true (List.all_eq_true.mp hi _ ht)
  obtain ⟨o,ho,hc,hval⟩ := sparseRow_represents (coreObjectiveTerms f) (coreObjectiveRhs f)
    (fun i : Fin r.data.bounds.length => (1000000:ℝ)*x i.val) ix
  refine ⟨_,o,100000000000*100000000,by norm_num,box_physical x bounds _ hb,select_physical n x hr,?_,?_,?_⟩
  · rw [ob];exact ho
  · rw [ob];exact hc
  · have hv := termValue_scaled _ x 1000000 ix
    norm_num only [Nat.cast_ofNat] at hv
    rw [ob,coreObjective,sparseRow_rhs,hval,hv]
    have bound := coreObjective_upper f x nonneg
    have threshold : (r.data.limit:ℝ)≤(r.data.sign:ℝ)*r.data.endpoint*100000000000*100000000 := by exact_mod_cast hl
    simp only [f,Affine.eval_mult,Rat.cast_intCast] at bound
    unfold coreValues
    linarith only [bound,threshold]

theorem core_terminal (x : Nat → ℝ)
    (bounds : ∀ i : Fin 177, (coreBounds i.val).1 ≤ (1000000:ℝ)*x i.val ∧ (1000000:ℝ)*x i.val ≤ (coreBounds i.val).2)
    (r : Checked rows) (hb : r.data.bounds=coreDataBox)
    (hr : selectedRows rows (Row.holds (fun i : Fin 177 => 1000000*x i.val)) r.data.count r.data.blob)
    (zero : r.data.objective.agrees ⟨0,0,0⟩=true) (hl : r.data.limit≤ -1) : False := by
  have n : r.data.bounds.length=177 := hb ▸ fixed_length
  have hh := r.bound (terminal_instance rows r.data (fun i => (1000000:ℝ)*x i.val) (box_physical x bounds _ hb)
    (select_physical n x hr) (Row.eq_of_agrees zero) hl)
  linarith

end AmbidextrousSofa.Radix
