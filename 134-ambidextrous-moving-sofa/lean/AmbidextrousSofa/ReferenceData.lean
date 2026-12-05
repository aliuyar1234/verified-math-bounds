import AmbidextrousSofa.Fractions
import AmbidextrousSofa.Bellman

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

@[simp] theorem Frac.val_zero : Frac.val 0=0 := by simpa only [Nat.cast_zero] using Frac.val_nat 0
@[simp] theorem Frac.val_two : Frac.val 2=2 := by exact Frac.val_nat 2

structure LabelData where
  t : Frac
  n : Frac
  b : Frac
  c : Frac
  v : Frac
deriving Inhabited

structure Reference (N : ℕ) where
  lab : Fin (N+1) → LabelData
  cuts : Fin (N+2) → Frac
  l : Frac
  r : Frac
  cap : Frac

namespace LabelData
def ap (a : LabelData) := (a.n-a.c+a.b)/(a.t+a.n)
def prim (a : LabelData) (x : Frac) :=
  let u := Frac.top 0 (x-a.ap)
  a.t*x*x/2-a.b*x-(a.t+a.n)*u*u/2

@[simp] theorem eval_ap (a : LabelData) : a.ap.val=apex a.t.val a.n.val a.b.val a.c.val := by simp [ap,apex]
@[simp] theorem eval_prim (a : LabelData) (x : Frac) :
    (a.prim x).val=primitive a.t.val a.n.val a.b.val a.c.val x.val := by
  simp [prim,primitive,risePrimitive,pow_two]
  ring
end LabelData

namespace Reference
def leftCheck {N} (w : Reference N) (i : Fin (N+1)) :=
  let a := w.lab i
  Frac.le (-(a.prim w.l)) a.v
def rightCheck {N} (w : Reference N) (i : Fin (N+1)) :=
  let a := w.lab i
  Frac.le (a.v+a.prim w.r) w.cap
def edgeCheck {N} (w : Reference N) (i j : Fin (N+1)) : Bool :=
  if j < i then
    let a := w.lab i
    let b := w.lab j
    let x := (a.n-a.c+b.b)/(a.n+b.t)
    if Frac.lt w.l x && Frac.lt x w.r && Frac.le a.ap x && Frac.le x b.ap then
      Frac.le (a.v+a.prim x-b.prim x) b.v else true
  else true
def orderCheck {N} (w : Reference N) (i j : Fin (N+1)) : Bool :=
  if i < j then Frac.lt (w.lab i).t (w.lab j).t && Frac.lt (w.lab j).n (w.lab i).n else true
def positiveCheck {N} (w : Reference N) (i : Fin (N+1)) :=
  Frac.lt 0 (w.lab i).t && Frac.lt 0 (w.lab i).n
def spanScore {N} (w : Reference N) (i : Fin (N+1)) :=
  let a := w.lab i.rev
  a.prim (w.cuts i.succ)-a.prim (w.cuts i.castSucc)

def scoreList : List Frac → Frac
  | [] => 0
  | x::xs => x+scoreList xs

@[simp] theorem scoreList_val (xs : List Frac) : (scoreList xs).val = (xs.map Frac.val).sum := by
  induction xs with
  | nil => simp [scoreList]
  | cons x xs ih => simp [scoreList,ih]

structure Valid {N : ℕ} (w : Reference N) : Prop where
  interval : Frac.lt w.l w.r=true
  leftCut : Frac.eqv (w.cuts 0) w.l=true
  rightCut : Frac.eqv (w.cuts (Fin.last (N+1))) w.r=true
  sorted : ∀ i : Fin (N+1), Frac.le (w.cuts i.castSucc) (w.cuts i.succ)=true
  positive : ∀ i, positiveCheck w i=true
  ordered : ∀ i j, orderCheck w i j=true
  left : ∀ i, leftCheck w i=true
  right : ∀ i, rightCheck w i=true
  edges : ∀ i j, edgeCheck w i j=true
  score : Frac.eqv (scoreList (List.ofFn w.spanScore)) w.cap=true

noncomputable def T {N} (w : Reference N) (i) := (w.lab i).t.val
noncomputable def n {N} (w : Reference N) (i) := (w.lab i).n.val
noncomputable def b {N} (w : Reference N) (i) := (w.lab i).b.val
noncomputable def c {N} (w : Reference N) (i) := (w.lab i).c.val
noncomputable def p {N} (w : Reference N) (i) := (w.cuts i).val

theorem schedule {N} {w : Reference N} (hw : Valid w) : ScheduleOK w.T w.n := by
  have pos (i) := hw.positive i
  simp only [positiveCheck,Bool.and_eq_true,Frac.lt_true,Frac.val_zero] at pos
  have ord (i j : Fin (N+1)) (h : i < j) := hw.ordered i j
  simp only [orderCheck] at ord
  exact ⟨fun i => (pos i).1,fun i => (pos i).2,
    fun i j h => Frac.lt_true.mp (Bool.and_eq_true_iff.mp (by simpa only [ite_eq_left h] using ord i j h)).1,
    fun i j h => Frac.lt_true.mp (Bool.and_eq_true_iff.mp (by simpa only [ite_eq_left h] using ord i j h)).2⟩

theorem partition {N} {w : Reference N} (hw : Valid w) : w.p ∈ partitions N w.l.val w.r.val :=
  ⟨Frac.eqv_true.mp hw.leftCut,Frac.eqv_true.mp hw.rightCut,Fin.monotone_iff_le_succ.mpr (fun k => Frac.le_true.mp (hw.sorted k))⟩

theorem exact_max {N} {w : Reference N} (hw : Valid w) :
    partitionValue w.T w.n w.b w.c w.p=orderedIntegral w.T w.n w.b w.c w.l.val w.r.val := by
  have ok := schedule hw
  have hp := partition hw
  have hscore : partitionValue w.T w.n w.b w.c w.p=w.cap.val := by
    have hh := Frac.eqv_true.mp hw.score
    rw [scoreList_val,List.map_ofFn,List.sum_ofFn] at hh
    rw [← hh,partitionValue_eq_integrals w.T w.n w.b w.c (fun i => add_pos (ok.positiveLeft i) (ok.positiveRight i)) hp]
    apply Finset.sum_congr rfl
    intro i _
    rw [primitive_diff (add_pos (ok.positiveLeft i.rev) (ok.positiveRight i.rev)) (hp.2.2 (Fin.castSucc_le_succ i))]
    simp [spanScore,T,n,b,c,p]
  refine le_antisymm (le_csSup ((partitions_compact ..).image (partitionValue_continuous ..)).bddAbove ⟨_,hp,rfl⟩) ?_
  rw [hscore]
  apply bellman_upper w.T w.n w.b w.c (fun i => (w.lab i).v.val) ok (Frac.lt_true.mp hw.interval)
  · intro i
    simpa [leftCheck,T,n,b,c] using hw.left i
  · intro i
    simpa [rightCheck,T,n,b,c] using hw.right i
  · intro i j hij
    let x := ((w.lab i).n-(w.lab i).c+(w.lab j).b)/((w.lab i).n+(w.lab j).t)
    change w.l.val < _ → _
    intro hl hr ha hA
    have h₁ : Frac.lt w.l x=true := Frac.lt_true.mpr (by simpa [x,T,n,b,c] using hl)
    have h₂ : Frac.lt x w.r=true := Frac.lt_true.mpr (by simpa [x,T,n,b,c] using hr)
    have h₃ : Frac.le (w.lab i).ap x=true := Frac.le_true.mpr (by simpa [x,T,n,b,c] using ha)
    have h₄ : Frac.le x (w.lab j).ap=true := Frac.le_true.mpr (by simpa [x,T,n,b,c] using hA)
    have he := hw.edges i j
    change (if j < i then if Frac.lt w.l x && Frac.lt x w.r && Frac.le (w.lab i).ap x && Frac.le x (w.lab j).ap
      then Frac.le ((w.lab i).v+(w.lab i).prim x-(w.lab j).prim x) (w.lab j).v else true else true)=true at he
    simpa [hij,h₁,h₂,h₃,h₄,x,T,n,b,c] using he

end Reference
end AmbidextrousSofa.Ordered
