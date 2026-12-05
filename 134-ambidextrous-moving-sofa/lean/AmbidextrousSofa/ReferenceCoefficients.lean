import AmbidextrousSofa.ReferenceData
import AmbidextrousSofa.AffinePlane

namespace AmbidextrousSofa.Ordered
namespace Reference

def qVariation {α : Type*} (s v d : α → Frac) : List α → Frac
  | [] => 0
  | [_] => 0
  | a::b::xs =>
    let tail := qVariation s v d (b::xs)
    if Frac.eqv (d a) (d b) then tail else
    (v b-v a)*(d b-d a)/(s b-s a)+tail

theorem qVariation_val {α : Type*} (s v d : α → Frac) (ls : List α) :
    (qVariation s v d ls).val=firstVariation (fun i => (s i).val) (fun i => (v i).val)
      (fun i => (d i).val) ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [qVariation,firstVariation]
  | singleton a => simp [qVariation,firstVariation]
  | cons_cons a b xs _ ih =>
    rw [qVariation,firstVariation]
    split_ifs with h
    · simp [Frac.eqv_true.mp h,ih]
    · simp [ih]

def nodes (N : ℕ) : List (Fin (N+1) ⊕ Fin (N+1)) :=
  ((List.finRange (N+1)).map Sum.inl) ++ ((List.finRange (N+1)).map Sum.inr)
def qSlope {N} (w : Reference N) := Sum.elim (fun i => -(w.lab i).n) (fun i => (w.lab i).t)
def qOffset {N} (w : Reference N) := Sum.elim (fun i => (w.lab i).c) (fun i => (w.lab i).b)

private theorem qNode {α β} (a : α → Frac) (b : β → Frac) :
    (fun i => (Sum.elim a b i).val)=Sum.elim (fun i => (a i).val) (fun i => (b i).val) := by
  funext i;cases i <;>rfl

theorem qGrad_val {N} (w : Reference N) (db dc : Fin (N+1) → Frac) :
    (qVariation w.qSlope w.qOffset (Sum.elim dc db) (nodes N)).val =
      edgeGradient w.T w.n w.b w.c (fun i => (db i).val) (fun i => (dc i).val) := by
  simp only [qVariation_val,edgeGradient,qSlope,qOffset,qNode,Frac.val_neg]
  rfl

def qSegment {N} (w : Reference N) (db dc : Fin (N+1) → Frac) (i : Fin (N+1)) : Frac :=
  if Frac.eqv (db i.rev) 0 && Frac.eqv (dc i.rev) 0 then 0 else
  if Frac.lt (w.cuts i.castSucc) (w.cuts i.succ) then
    let peak := Frac.top w.l (Frac.bot w.r (w.lab i.rev).ap)
    (-(db i.rev)*(peak-w.cuts i.castSucc)-dc i.rev*(w.cuts i.succ-peak))
  else 0

def qTangent {N} (w : Reference N) (db dc : Fin (N+1) → Frac) :=
  qVariation w.qSlope w.qOffset (Sum.elim dc db) (nodes N)+scoreList (List.ofFn (qSegment w db dc))

private theorem sum_filtered {α : Type*} (ls : List α) (test : α → Bool) (f : α → ℝ) :
    ((ls.filter test).map f).sum=(ls.map (fun x => if test x then f x else 0)).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => by_cases h : test x <;> simp [h,ih]

theorem qTangent_val {N} (w : Reference N) (db dc : Fin (N+1) → Frac) :
    (w.qTangent db dc).val=tangentSlope w.T w.n w.b w.c (fun i => (db i).val) (fun i => (dc i).val)
      w.l.val w.r.val w.p := by
  rw [qTangent,Frac.val_add,qGrad_val,tangentSlope,edgeGradient_eq,add_right_inj,scoreList_val]
  unfold activeSpans
  rw [sum_filtered,spans,List.map_ofFn,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,qSegment]
  by_cases h₁ : Frac.eqv (db i.rev) 0 && Frac.eqv (dc i.rev) 0
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h₁
    simp [h₁,segmentDerivative,Frac.eqv_true.mp hl,Frac.eqv_true.mp hr]
  · simp only [h₁]
    by_cases h : Frac.lt (w.cuts i.castSucc) (w.cuts i.succ)
    · have hh := Frac.lt_true.mp h
      simp [h,hh,segmentDerivative,clippedPeak,apex,T,n,b,c,p]
    · have hh : ¬(w.cuts i.castSucc).val<(w.cuts i.succ).val := fun hp => h (Frac.lt_true.mpr hp)
      simp [h,hh,p]

private theorem selfVariation {α : Type*} (s v : α → ℝ) (ls : List α) :
    firstVariation s v v ls=2*dirichletPath s v ls := by
  induction ls using List.twoStepInduction with
  | nil => simp [firstVariation,dirichletPath]
  | singleton a => simp [firstVariation,dirichletPath]
  | cons_cons a b xs _ ih =>
    simp only [firstVariation,dirichletPath,ih b,div_mul_eq_div_div]
    ring

def qD {N} (w : Reference N) := qVariation w.qSlope w.qOffset w.qOffset (nodes N)/2
theorem qD_val {N} (w : Reference N) : w.qD.val=D w.T w.n w.b w.c := by
  simp only [qD,Frac.val_div,Frac.val_two,qVariation_val,selfVariation,qSlope,qOffset,qNode,Frac.val_neg]
  change 2*D w.T w.n w.b w.c/2=D w.T w.n w.b w.c
  ring

def qunit {N : ℕ} (i j : Fin (N+1)) : Frac := if j=i then 1 else 0
theorem qunit_val {N : ℕ} (i : Fin (N+1)) :
    (fun j => (qunit i j).val)=unitDir i := by
  funext j
  by_cases h : j=i <;> simp [qunit,unitDir,h,show Frac.val 1=(1:ℝ) by simpa only [Nat.cast_one] using Frac.val_nat 1]

structure Coefficients (N : ℕ) where
  constant : Frac
  left : Fin (N+1) → Frac
  right : Fin (N+1) → Frac

structure Matches {N : ℕ} (w : Reference N) (a : Coefficients N) : Prop where
  left : ∀ i, Frac.eqv (w.qTangent (qunit i) (fun _ => 0)) (a.left i)=true
  right : ∀ i, Frac.eqv (w.qTangent (fun _ => 0) (qunit i)) (a.right i)=true
  offset : Frac.eqv (w.qD+w.cap-scoreList (List.ofFn (fun i => a.left i*(w.lab i).b+a.right i*(w.lab i).c)))
    a.constant=true

theorem matches_affine {N : ℕ} {w : Reference N} {a : Coefficients N} (hw : Valid w) (ha : Matches w a)
    (b c : Fin (N+1) → ℝ) :
    a.constant.val+(∑ i, ((a.left i).val*b i+(a.right i).val*c i)) ≤
      totalEnergy w.T w.n b c w.l.val w.r.val := by
  let G := gamma w.T w.n w.b w.c w.l.val w.r.val w.p
  let E := eta w.T w.n w.b w.c w.l.val w.r.val w.p
  have HG (i) : G i=(a.left i).val := by
    have hh := Frac.eqv_true.mp (ha.left i)
    simp only [qTangent_val,qunit_val,Frac.val_zero] at hh
    exact hh
  have HE (i) : E i=(a.right i).val := by
    have hh := Frac.eqv_true.mp (ha.right i)
    simp only [qTangent_val,qunit_val,Frac.val_zero] at hh
    exact hh
  have hs := Frac.eqv_true.mp hw.score
  rw [scoreList_val,List.map_ofFn,List.sum_ofFn] at hs
  have hpart : partitionValue w.T w.n w.b w.c w.p=w.cap.val := by
    have ok := schedule hw
    have hp := partition hw
    rw [← hs,partitionValue_eq_integrals w.T w.n w.b w.c (fun i => add_pos (ok.positiveLeft i) (ok.positiveRight i)) hp]
    apply Finset.sum_congr rfl
    intro i _
    rw [primitive_diff (add_pos (ok.positiveLeft i.rev) (ok.positiveRight i.rev)) (hp.2.2 (Fin.castSucc_le_succ i))]
    simp [spanScore,T,n,Reference.b,Reference.c,p]
  have hoff := Frac.eqv_true.mp ha.offset
  simp only [Frac.val_sub,Frac.val_add,qD_val,scoreList_val,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,Frac.val_mul] at hoff
  have h := exact_affine_support w.T w.n w.b w.c b c (schedule hw) (Frac.lt_true.mp hw.interval)
    (partition hw) (exact_max hw)
  unfold planeConstant at h
  change _+_-(∑ i, (G i*w.b i+E i*w.c i))+(∑ i, (G i*b i+E i*c i)) ≤ _ at h
  simp only [HG,HE,hpart] at h
  rw [← hoff]
  exact h

end Reference
end AmbidextrousSofa.Ordered
