import AmbidextrousSofa.CoreObjective
import AmbidextrousSofa.CoreWitness
import AmbidextrousSofa.CoreScalar
import AmbidextrousSofa.ApertureState

namespace AmbidextrousSofa.Radix
open Set

def intervalValue (upper : Bool) : QTerms → ℚ
  | [] => 0
  | (j,a)::ts =>
    let p := coreBounds j
    a*(if ((0≤a)==upper) then (p.2:ℚ) else (p.1:ℚ))+intervalValue upper ts

theorem intervalValue_bounds {ps z} (w : CoreWitness ps z) (ts : QTerms) (ok : ∀ t ∈ ts,t.1<177) :
    (intervalValue false ts:ℝ) ≤ 1000000*qEval (coreColumn ps z) ts ∧
      1000000*qEval (coreColumn ps z) ts ≤ (intervalValue true ts:ℝ) := by
  induction ts with
  | nil => simp [intervalValue,qEval]
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    have H := w.bounded ⟨j,ok (j,a) (by simp)⟩
    change ((coreBounds j).1:ℝ)≤1000000*coreColumn ps z j ∧ 1000000*coreColumn ps z j≤((coreBounds j).2:ℝ) at H
    obtain ⟨hl,hu⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    by_cases ha : 0≤a
    · have h : (0:ℝ)≤a := by exact_mod_cast ha
      simp only [intervalValue,ha,decide_true,show (true==false)=false from rfl,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
        Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,qEval]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left H.1 h,mul_le_mul_of_nonneg_left H.2 h,hl,hu]
    · have h : (a:ℝ)≤0 := by exact_mod_cast (le_of_not_ge ha)
      simp only [intervalValue,ha,decide_false,show (false==true)=false from rfl,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
        Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,qEval]
      constructor <;> linarith only [mul_le_mul_of_nonpos_left H.1 h,mul_le_mul_of_nonpos_left H.2 h,hl,hu]

def coreInterval (f : Affine) (right : Bool) := 1000000*f.constant+intervalValue right (Affine.combine f.terms)

theorem coreInterval_bounds {ps z} (w : CoreWitness ps z) (f : Affine) (ok : f.inRange 177=true) :
    (coreInterval f false:ℝ)≤1000000*f.val (coreColumn ps z) ∧
    1000000*f.val (coreColumn ps z)≤(coreInterval f true:ℝ) := by
  have H := intervalValue_bounds w (Affine.combine f.terms)
    (Affine.indices_combine f.terms (fun t ht => of_decide_eq_true (List.all_eq_true.mp ok t ht)))
  rw [Affine.eval_combine] at H
  simp only [coreInterval,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Affine.val]
  constructor <;> linarith only [H.1,H.2]

abbrev CoreSnapshot := List (Int × Int)
def coreSnap (s : CoreSnapshot) (i : Nat) : Int × Int := if i<30 then s.getD i (0,0) else (0,0)
def initialEntry (s : CoreSnapshot) (i : Fin 30) :=
  let f := formAt i.val
  let ab := coreSnap s i.val
  f.inRange 177 && (if i.val=25 then decide (ab.1≤0) else decide ((ab.1:ℚ)≤coreInterval f false)) &&
    decide (coreInterval f true≤(ab.2:ℚ))

theorem outside_core (x : Nat → ℝ) {j : Nat} (h : ¬j<30) : coreValues x j=0 := by
  have ln : coreForms.length=30 := by decide
  unfold coreValues
  rw [List.getD_eq_default _ _ (by omega),Affine.eval_cn]
  norm_num

theorem initial_core_state {ps z} (w : CoreWitness ps z) (s : CoreSnapshot)
    (h : ∀ i : Fin 30,initialEntry s i=true) : within (coreSnap s) (coreValues (coreColumn ps z)) := by
  intro j
  by_cases hj : j<30
  · let i : Fin 30 := ⟨j,hj⟩
    obtain ⟨⟨hg,hl⟩,hr⟩ := Bool.and_eq_true_iff.mp (h i) |>.imp_left Bool.and_eq_true_iff.mp
    have H := coreInterval_bounds w (formAt j) hg
    have hi : coreInterval (formAt j) true ≤ ((coreSnap s j).2:ℚ) := of_decide_eq_true hr
    have hi' : (coreInterval (formAt j) true:ℝ) ≤ (coreSnap s j).2 := by exact_mod_cast hi
    refine ⟨?_,H.2.trans hi'⟩
    by_cases hd : j=25
    · subst j
      have hh : (coreSnap s 25).1≤0 := of_decide_eq_true (by simpa only [i,ite_true] using hl)
      have hd' := w.delta
      have V : (formAt 25).val (coreColumn ps z)=coreLeft ps 0-coreRight ps (Fin.last 43) := by
        rw [formAt_tail.2.1,deltaExpr,Affine.eval_sub,bVar,cVar,Affine.eval_var,Affine.eval_var,core_B,core_C]
      change _≤1000000*(formAt 25).val _
      rw [V]
      have h' : ((coreSnap s 25).1:ℝ)≤0 := by exact_mod_cast hh
      linarith only [hd',h']
    · have low : (↑(coreSnap s j).1:ℚ) ≤ coreInterval (formAt j) false :=
        of_decide_eq_true (by simpa only [i,ite_eq_right hd] using hl)
      have hl' : ((coreSnap s j).1:ℝ) ≤ (coreInterval (formAt j) false:ℝ) := by exact_mod_cast low
      exact hl'.trans H.1
  · simp [coreSnap,hj,outside_core _ hj]

end AmbidextrousSofa.Radix
