import CoveringSystems.Potential

namespace CoveringSystems
open PrimeStage

/-- A congruence written as the prime-power coordinates it fixes. -/
inductive Pattern : List PrimeStage → Type
  | here {b bs} (e : Fin (b.depth+1)) (r : Int) : Pattern (b::bs)
  | later {b bs} (e : Fin (b.depth+2)) (r : Int) (rest : Pattern bs) : Pattern (b::bs)

namespace Pattern

def holds : {bs : List PrimeStage} → Pattern bs → Int → Prop
  | b::_, .here e r, n => ((b.prime^(e.val+1) : Nat) : Int) ∣ n-r
  | b::_, .later e r c, n => ((b.prime^e.val : Nat) : Int) ∣ n-r ∧ c.holds n

def column : {bs : List PrimeStage} → Pattern bs → PrimeStage.Index bs → Rat
  | b::_, .here e _, none => b.u^(e.val+1)
  | _::_, .later .., none => 0
  | _::_, .here .., some _ => 0
  | _::_, .later e _ c, some (v,i) => if v = e.val then c.column i else 0

def vector {bs : List PrimeStage} (cs : List (Pattern bs)) (i : Index bs) : Rat :=
  (cs.map (fun c => c.column i)).sum

theorem column_nonneg {bs} (c : Pattern bs) : Nonneg c.column := by
  induction c with
  | @here b bs e r => intro i; cases i with
    | none => exact Rat.pow_nonneg (Rat.le_of_lt b.u_pos)
    | some z => exact Rat.le_refl
  | @later b bs e r c ih => intro i; cases i with
    | none => exact Rat.le_refl
    | some z => rcases z with ⟨v,j⟩; simp [column]; split <;> first | exact ih j | exact Rat.le_refl

theorem vector_nonneg {bs} (cs : List (Pattern bs)) : Nonneg (vector cs) := by
  intro i
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih => exact Rat.add_nonneg (column_nonneg c i) ih

def rawNow {b bs} : Pattern (b::bs) → Option (Nat × Int)
  | .here e r => some (b.prime^(e.val+1),r)
  | .later .. => none

def after {b bs} (test : Nat → Int → Bool) : Pattern (b::bs) → Option (Pattern bs)
  | .here .. => none
  | .later e r c => if test e.val r then some c else none

def zeroTest (e : Nat) (_ : Int) := decide (e=0)
def levelTest (t e : Nat) (_ : Int) := decide (e ≤ t)
def residueTest (q t e : Nat) (r : Int) := decide (ResidueStage.Hits (q^e,r) t)

def toConstraint {b bs} : Pattern (b::bs) → Option (PrimeStep.Constraint (Index bs))
  | .here .. => none
  | .later e r c => if e.val = 0 then none else some ⟨e.val-1,r,c.column,column_nonneg c⟩

private theorem vector_cons {bs} (c : Pattern bs) (cs : List (Pattern bs)) :
    vector (c::cs) = shift c.column (vector cs) := by funext i; rfl

private theorem vector_after_cons {b bs} (test : Nat → Int → Bool) (c : Pattern (b::bs)) (cs : List (Pattern (b::bs))) :
    vector ((c::cs).filterMap (after test)) =
      match after test c with
      | none => vector (cs.filterMap (after test))
      | some z => shift z.column (vector (cs.filterMap (after test))) := by
  rw [List.filterMap_cons]; cases after test c <;> rfl

private theorem state_sum (cs : List (PrimeStep.Constraint ι)) (hit : PrimeStep.Constraint ι → Nat → Bool)
    (x : ι → Rat) (t : Nat) (i : ι) : PrimeStep.state cs hit x t i = x i +
      (cs.map (fun z => if hit z t then z.weight i else 0)).sum := by
  unfold PrimeStep.state
  induction cs generalizing x with
  | nil => simp [actual]; grind
  | cons c cs ih =>
    simp only [List.map_cons, actual, List.sum_cons]
    rw [ih]
    change (if hit c t then shift x c.weight else x) i + _ = _
    cases hit c t <;> simp [shift] <;> grind only

private theorem perm_sum {xs ys : List α} (hp : xs.Perm ys) (f : α → Rat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction hp with
  | nil => rfl
  | cons a _ h => simp [h]
  | swap a b l => simp; grind only
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem state_perm {cs ds : List (PrimeStep.Constraint ι)} (h : cs.Perm ds)
    (hit : PrimeStep.Constraint ι → Nat → Bool) (x : ι → Rat) (t : Nat) :
    PrimeStep.state cs hit x t = PrimeStep.state ds hit x t := by
  funext i; rw [state_sum,state_sum,perm_sum h]

private theorem state_cons (c : PrimeStep.Constraint ι) (cs : List (PrimeStep.Constraint ι))
    (hit : PrimeStep.Constraint ι → Nat → Bool) (x : ι → Rat) (t : Nat) :
    PrimeStep.state (c::cs) hit x t = if hit c t then shift c.weight (PrimeStep.state cs hit x t)
      else PrimeStep.state cs hit x t := by
  funext i; cases he : hit c t <;> simp only [ite_eq_left, ite_eq_right, Bool.false_eq_true, not_false_eq_true]
  all_goals simp [state_sum, shift, he]; grind only

private theorem state_shift (cs : List (PrimeStep.Constraint ι)) (hit : PrimeStep.Constraint ι → Nat → Bool)
    (x w : ι → Rat) (t : Nat) : PrimeStep.state cs hit (shift w x) t = shift w (PrimeStep.state cs hit x t) := by
  funext i; simp [state_sum,shift]; grind only

def sorted {b bs} (cs : List (Pattern (b::bs))) := (cs.filterMap toConstraint).mergeSort
  (fun c d => decide (c.level ≤ d.level))

theorem sorted_order {b bs} (cs : List (Pattern (b::bs))) :
    (sorted cs).Pairwise (fun i j => i.level ≤ j.level) := by
  have h := List.pairwise_mergeSort (le := fun (i j : PrimeStep.Constraint (Index bs)) => decide (i.level ≤ j.level))
    (by intro i j k; simp; omega) (by intro i j; simp; omega) (cs.filterMap toConstraint)
  simpa [sorted] using h

theorem sorted_depth {b bs} (cs : List (Pattern (b::bs))) : ∀ c ∈ sorted cs, c.level ≤ b.depth := by
  intro c hc
  have h := (List.mergeSort_perm _ _).mem_iff.mp hc
  obtain ⟨d,_,hd⟩ := List.mem_filterMap.mp h
  cases d with
  | here e r => simp [toConstraint] at hd
  | later e r z =>
    have he := e.isLt
    simp only [toConstraint] at hd
    split at hd
    · contradiction
    · cases hd; simp; omega

private theorem state_after {b bs} (cs : List (Pattern (b::bs))) (t : Nat)
    (hit : PrimeStep.Constraint (Index bs) → Nat → Bool) (test : Nat → Int → Bool)
    (hzero : ∀ r, test 0 r = true)
    (hpos : ∀ (e : Fin (b.depth+2)) (r : Int) (z : Pattern bs) (_ : e.val ≠ 0),
      hit ⟨e.val-1,r,z.column,column_nonneg z⟩ t = test e.val r) :
    PrimeStep.state (sorted cs) hit (vector (cs.filterMap (after zeroTest))) t = vector (cs.filterMap (after test)) := by
  unfold sorted
  rw [state_perm (List.mergeSort_perm ..)]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [vector_after_cons,vector_after_cons,List.filterMap_cons]
    cases c with
    | here e r => exact ih
    | later e r z =>
      by_cases he : e.val = 0
      · simp [after,toConstraint,zeroTest,he,hzero,state_shift,ih]
      · cases ht : test e.val r <;> simp [after,toConstraint,zeroTest,he,state_cons,hpos e r z he,ht,ih]

theorem actual_after {b bs} (cs : List (Pattern (b::bs))) (t : Nat) :
    PrimeStep.state (sorted cs) (PrimeStep.onResidues b.prime) (vector (cs.filterMap (after zeroTest))) t =
      vector (cs.filterMap (after (residueTest b.prime t))) := by
  apply state_after
  · intro r; simp [residueTest, ResidueStage.Hits]
  · intro e r z he
    simp [PrimeStep.onResidues, residueTest, Nat.sub_add_cancel (show 1 ≤ e.val by omega)]

theorem aligned_after {b bs} (cs : List (Pattern (b::bs))) (t : Nat) :
    PrimeStep.state (sorted cs) PrimeStep.onLevels (vector (cs.filterMap (after zeroTest))) t =
      vector (cs.filterMap (after (levelTest t))) := by
  apply state_after
  · intro r; simp [levelTest]
  · intro e r z he; simp [PrimeStep.onLevels,levelTest, Nat.sub_add_cancel (show 1 ≤ e.val by omega)]

theorem vector_zero {b bs} (cs : List (Pattern (b::bs))) (i : Index bs) :
    vector (cs.filterMap (after zeroTest)) i = vector cs (some (0,i)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [vector_after_cons,vector_cons]; cases c with
    | here e r => simpa [after,shift,column, Rat.zero_add] using ih
    | later e r z => by_cases h : e.val = 0 <;> simp [h, after,shift,column,zeroTest,ih, Eq.comm, Rat.zero_add]

private theorem more_levels {b bs} (cs : List (Pattern (b::bs))) (t : Nat) (i : Index bs) :
    vector (cs.filterMap (after (levelTest (t+1)))) i = vector (cs.filterMap (after (levelTest t))) i +
      vector cs (some (t+1,i)) := by
  induction cs with
  | nil => simp [vector]; grind
  | cons c cs ih =>
    rw [vector_after_cons, vector_after_cons, vector_cons]
    cases c with
    | here e r => simpa [after,shift,column, Rat.zero_add] using ih
    | later e r z =>
      by_cases h : e.val ≤ t <;> by_cases he : e.val = t+1 <;> by_cases hn : e.val ≤ t+1 <;>
        first | omega | (simp [after,levelTest,shift,column, *, Eq.comm] <;> grind only)

theorem vector_levels {b bs} (cs : List (Pattern (b::bs))) (t : Nat) :
    vector (cs.filterMap (after (levelTest t))) = Columns.prefixSum (fun z => vector cs (some z)) t := by
  funext i; induction t with
  | zero =>
    have he : levelTest 0 = zeroTest := by funext e r; simp [levelTest,zeroTest]
    rw [he]; simpa [Columns.prefixSum,Columns.extra,shift,Rat.add_zero] using vector_zero cs i
  | succ t ih =>
    change _ = vector cs (some (0,i)) + (Columns.extra (fun z => vector cs (some z)) t i + vector cs (some (t+1,i)))
    rw [more_levels,ih]; simp only [Columns.prefixSum, shift, Rat.add_assoc]

end Pattern
end CoveringSystems
