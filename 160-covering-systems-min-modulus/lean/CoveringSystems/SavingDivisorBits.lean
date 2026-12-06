import CoveringSystems.SavingMaskCutoff

namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits
open DivisorModel Census.Summary

def present (word need : Nat) : Nat := if word &&& need=need then 1 else 0

def count (requirements : Nat→Nat) (word : Nat) : Nat→Nat
  | 0 => 0
  | m+1 => count requirements word m+present word (requirements (m+1))

theorem subset_bits {x a : Nat} :
    x &&& a=a ↔ ∀ i, a.testBit i=true → x.testBit i=true := by
  constructor
  · intro eq i hi
    have e:=congrArg (fun z : Nat=>z.testBit i) eq
    simpa [Nat.testBit_and,hi] using e
  · intro h;apply Nat.eq_of_testBit_eq;intro i
    cases v : a.testBit i <;> simp [Nat.testBit_and,v,h]

private theorem subset_union {x a b : Nat} :
    x &&& (a ||| b)=a ||| b ↔ x &&& a=a ∧ x &&& b=b := by
  simp only [subset_bits,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · intro h;exact ⟨fun i a=>h i (Or.inl a),fun i b=>h i (Or.inr b)⟩
  · rintro ⟨l,r⟩ i (h|h);exact l i h;exact r i h

private theorem quiet (x flag a : Nat) (away : flag &&& a=0) :
    (x ||| flag) &&& a=x &&& a := by rw [Nat.and_or_distrib_right,away,Nat.or_zero]

private theorem added (x flag : Nat) : (x ||| flag) &&& flag=flag := by
  apply subset_bits.mpr;intro i h;simp [Nat.testBit_or,h]

/-- A single check per divisor describes adding this prime to any current mask. -/
def rule (requirements : Nat→Nat) (p flag d : Nat) :=
  if p∣d then decide (0<flag ∧ requirements d=requirements (d/p) ||| flag ∧ flag &&& requirements (d/p)=0)
  else decide (flag &&& requirements d=0)

private theorem update_present {req : Nat→Nat} {p flag x d : Nat}
    (free : x &&& flag=0) (good : rule req p flag d=true) :
    present (x ||| flag) (req d)=present x (req d)+(if p∣d then present x (req (d/p)) else 0) := by
  unfold rule at good
  by_cases dvd : p∣d
  · rw [ite_eq_left dvd] at good ⊢
    obtain ⟨pos,eq,disj⟩:=of_decide_eq_true good
    have unseen : ¬ x &&& flag=flag := by omega
    simp only [eq,present,subset_union,unseen,and_false,ite_false,Nat.zero_add,added,and_true,quiet _ _ _ disj]
  · rw [ite_eq_right dvd] at good ⊢
    simp only [present,quiet _ _ _ (of_decide_eq_true good),Nat.add_zero]

theorem grow {req : Nat→Nat} {cut p flag x : Nat} (free : x &&& flag=0)
    (rules : ∀ d, 0<d → d≤cut → rule req p flag d=true) (m : Nat) (inside : m≤cut) :
    count req (x ||| flag) m=count req x m+count req x (m/p) := by
  induction m with
  | zero => simp [count]
  | succ k ih =>
    rw [count,ih (by omega),update_present free (rules _ (by omega) inside)]
    by_cases dvd : p∣k+1
    · simp only [dvd,ite_true,Nat.succ_div_of_dvd dvd,count,Nat.add_assoc,Nat.add_left_comm]
    · simp only [dvd,ite_false,Nat.succ_div_of_not_dvd dvd,count,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add]

theorem restrict {req : Nat→Nat} {cut x y visible : Nat}
    (same : x &&& visible=y &&& visible)
    (encloses : ∀ d, 0<d → d≤cut → visible &&& req d=req d) (m : Nat) (inside : m≤cut) :
    count req x m=count req y m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have cap:=encloses (k+1) (by omega) inside
    have eq:=congrArg (fun z : Nat=>z &&& req (k+1)) same
    simp only [Nat.and_assoc,cap] at eq
    simp only [count,ih (by omega),present,eq]

/-- A bitwise edge identity certifies every retained divisor count at once. -/
theorem edge {req : Nat→Nat} {asks later : Nat→Nat→Prop} {cut next h p flag x y vis ds}
    (known : CutoffCounts asks cut h (count req x) ds) (rough : 29≤p) (e : Nat)
    (pos : ∀ d ∈ ds, 0<d) (short : cut<29^2) (shrink : next≤cut)
    (nested : ∀ m r, later m r → asks m r) (free : x &&& flag=0)
    (rules : ∀ d, 0<d → d≤next → rule req p flag d=true)
    (encloses : ∀ d, 0<d → d≤next → vis &&& req d=req d)
    (same : y &&& vis=(if e=0 then x else x ||| flag) &&& vis)
    (discarded : ∀ m r, later m r → next<m → m≤cut → r+firstLayer p e (count req x) m≤h*(e+1)) :
    CutoffCounts later next (h*(e+1)) (count req y) (extend p ds e) := by
  apply known.advance rough e pos short shrink nested _ discarded
  intro m hm
  rw [restrict same encloses m hm]
  by_cases z : e=0
  · simp [firstLayer,z]
  · simp only [firstLayer,z,ite_false];exact grow free rules m hm

end CoveringSystems.SavingLedger.RoughStage.DivisorBits
