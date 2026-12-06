import CoveringSystems.MiddlePrice
import CoveringSystems.StrikeTrace

namespace CoveringSystems.HeightAtoms.Middle
open DivisorModel PrimeStage

structure State where
  word : Nat
  mean : Nat
  cost : Nat
  deriving DecidableEq

def State.cells (s : State) (i : Nat) := field 64 s.word i

structure Row where
  prime : Nat
  cap : Nat
  k : Nat
  weights : Nat
  cuts : Nat
  output : State

def checks (base : PrefixBank) (g : Geometry) (s : State) (row : Row) : Bool :=
  let p := row.prime
  let a := row.cap
  let num := a*(p-1)
  let cuts := field 16 row.cuts
  let sub := deduction base g s.cells cuts num
  decide (row.k≤60) && checkWeights p a row.k row.weights &&
    checkCells g s.cells row.output.cells row.k row.weights 0 g.size &&
    checkCuts base g s.cells cuts num &&
    decide ((R4.advance ⟨0,s.mean,0⟩ p).mean ≤ row.output.mean ∧
      s.cost+quote s.mean sub p a ≤ row.output.cost)

def MeanOK (pre : List PrimeStage) (m : Nat) := (pre.map firstFactor).prod*(FixedLaw.scale : Rat) ≤ (m : Rat)

private theorem prod_concat (xs ys : List Rat) : (xs++ys).prod=xs.prod*ys.prod := by
  induction xs with
  | nil => simp [Rat.one_mul]
  | cons x xs ih => simp only [List.cons_append,List.prod_cons,ih,Rat.mul_assoc]

def Scheduled (b : PrimeStage) : Prop :=
  Schedule.entry b.depth R4.caps b.prime=some b ∧ R4.listed b.prime=true ∧
  29≤b.prime ∧ 60≤b.depth

theorem checked (base : PrefixBank) (pre past : List PrimeStage) (bv : BaseValid base pre)
    (g : Geometry) (linked : Linked g) (unique : ((List.range g.size).map g.height).Nodup)
    (pos : ∀ i, i<g.size → 0<g.height i) (s : State) (r : Row)
    (b : PrimeStage) (sch : Scheduled b) (pEq : r.prime=b.prime) (aEq : r.cap=(R4.caps b.prime).val)
    (ok : checks base g s r=true) (old : Good g s.cells past) (mean : MeanOK (pre++past) s.mean) :
    Good g r.output.cells (past++[b]) ∧ MeanOK ((pre++past)++[b]) r.output.mean ∧
    (s.cost : Rat)+StrikeGrid.raw (pre++past) b.prime (R4.caps b.prime).val*(FixedLaw.scale : Rat) ≤ (r.output.cost : Rat) := by
  obtain ⟨entry,listed,_,depth⟩ := sch
  obtain ⟨_,_,cap⟩ := R4.entry_info entry
  have ha := Nat.le_of_lt_succ (R4.caps b.prime).isLt
  simp only [checks,pEq,aEq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨small,ws⟩,rows⟩,cut⟩,means,costs⟩ := ok
  refine ⟨row_valid g linked old b ha cap small (by omega) ws rows,?_,?_⟩
  · have h := (R4.advance_sound entry listed ⟨0,s.mean,0⟩).1
    have H := Rat.mul_le_mul_of_nonneg_right mean (Rat.le_trans (by decide : (0 : Rat)≤1) (show 1≤firstFactor b by
      have := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt (inverseGap_pos b)); unfold firstFactor; grind only))
    have U := Rat.natCast_le_natCast.mpr means
    unfold MeanOK
    rw [List.map_append,prod_concat]; simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
    change (s.mean : Rat)*firstFactor b ≤ _ at h; grind only
  · have charge := deduction_sound base bv g s.cells (field 16 r.cuts) _ old unique pos cut
    have H := mean_height (pre++past) [1]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul] at H
    have M := Rat.mul_le_mul_of_nonneg_right H (Rat.natCast_nonneg (a:=FixedLaw.scale))
    have Q := quote_sound b.oneLt ha (Rat.le_trans M mean) charge
    have cost := Rat.natCast_le_natCast.mpr costs
    rw [Rat.natCast_add] at cost; grind only

def ending (s : State) : List Row → State
  | [] => s
  | r::rs => ending r.output rs

def accept (base : PrefixBank) (g : Geometry) (s : State) : List Row → Bool
  | [] => true
  | r::rs => checks base g s r && accept base g r.output rs

abbrev key (r : Row) := (r.prime,r.cap)

inductive Trace (base : PrefixBank) (g : Geometry) : State → List (Nat × Nat) → State → Prop where
  | nil (s) : Trace base g s [] s
  | cons {r s z xs} : checks base g s r=true → Trace base g r.output xs z → Trace base g s (key r::xs) z

theorem trace_of_accept {base : PrefixBank} {g : Geometry} (s : State) (rs : List Row) (ok : accept base g s rs=true) :
    Trace base g s (rs.map key) (ending s rs) := by
  induction rs generalizing s with
  | nil => exact .nil _
  | cons r rs ih => obtain ⟨H,T⟩ := Bool.and_eq_true_iff.mp ok; exact .cons H (ih _ T)

theorem Trace.append (h : Trace base g s xs t) (k : Trace base g t ys dest) : Trace base g s (xs++ys) dest := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem Trace.sound (h : Trace base g s xs t) (pre past bs : List PrimeStage) (bv : BaseValid base pre)
    (linked : Linked g) (unique : ((List.range g.size).map g.height).Nodup)
    (positive : ∀ i, i<g.size → 0<g.height i) (stages : ∀ b∈bs, Scheduled b)
    (align : bs.map StrikeGrid.schedulePair=xs) (old : Good g s.cells past) (mean : MeanOK (pre++past) s.mean) :
    Good g t.cells (past++bs) ∧ MeanOK ((pre++past)++bs) t.mean ∧
    (s.cost : Rat)+StrikeGrid.rawSum (pre++past) bs*(FixedLaw.scale : Rat)≤(t.cost : Rat) := by
  induction h generalizing past bs with
  | nil =>
    cases bs with
    | nil => simpa [StrikeGrid.rawSum,Rat.zero_mul,Rat.add_zero] using And.intro old mean
    | cons => simp at align
  | @cons r s z xs ok _ ih =>
    cases bs with
    | nil => simp at align
    | cons b bs =>
      obtain ⟨pair,tail⟩ := List.cons.inj align
      obtain ⟨prime,cap⟩ := Prod.mk.inj pair
      have info := stages b (by simp)
      obtain ⟨G,M,C⟩ := checked base pre past bv g linked unique positive s r b info prime.symm cap.symm ok old mean
      have e : (pre++past)++[b]=pre++(past++[b]) := List.append_assoc ..
      obtain ⟨G',M',C'⟩ := ih (past++[b]) bs (fun q hq => stages q (by simp [hq])) tail G (e ▸ M)
      simp only [List.append_assoc,List.singleton_append] at G' M' ⊢
      refine ⟨G',M',?_⟩
      simp only [StrikeGrid.rawSum,ite_eq_left info.2.2.1, List.append_assoc] at C' ⊢
      grind only

end CoveringSystems.HeightAtoms.Middle
