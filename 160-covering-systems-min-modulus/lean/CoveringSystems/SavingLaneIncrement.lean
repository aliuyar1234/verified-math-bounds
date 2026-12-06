import CoveringSystems.SavingLaneReceipt
import CoveringSystems.SavingMaskRoute

namespace CoveringSystems.SavingLedger.PackedLanes.Batch
open Arithmetic RoughStage ProfileCell Census.Summary Monotone

structure JetInputs where
  localPrice : Nat
  target : Nat
  children : Nat → Nat

def JetInputs.cash (x : JetInputs) (k e : Nat) := if e<k then x.children e else 0

def JetInputs.header (x : JetInputs) (n k : Nat) :=
  bounded n 75 x.localPrice && bounded n 75 x.target && rangeOK (fun e => bounded n 75 (x.children e)) 0 k

def JetInputs.test (x : JetInputs) (n p a k : Nat) :=
  checkLe n x.target (increment n p a k x.localPrice (x.cash k))

private theorem weighted_le (l : List Nat) (w v : Nat → Nat) (M : Nat) (bound : ∀ i, i ∈ l → v i≤M) :
    (l.map (fun i => w i*v i)).sum≤(l.map w).sum*M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left (w i) (bound i (by simp))) (ih (fun t ht=>bound t (List.mem_cons_of_mem _ ht)))

theorem JetInputs.price_at (x : JetInputs) {n p a k : Nat}
    (mass : ((List.range k).map (FixedLaw.probability p a)).sum<2^64)
    (header : x.header n k=true) (receipt : x.test n p a k=true) (i : Nat) (idx : i<n) :
    laneAt x.target i ≤ laneAt x.localPrice i + FixedLaw.lower p a k (fun e=>laneAt (x.cash k e) i) := by
  obtain ⟨prior,children⟩:=Bool.and_eq_true_iff.mp header
  obtain ⟨localOk,targetOk⟩:=Bool.and_eq_true_iff.mp prior
  have child (e : Nat) : bounded n 75 (x.cash k e)=true := by
    unfold cash; split
    · exact each children e (by omega)
    · unfold bounded; simp [Nat.pow_pos]
  have cap (j : Nat) (hj : j<n) : ((List.range k).map (fun e=>FixedLaw.probability p a e*laneAt (x.cash k e) j)).sum<2^159 := by
    have bound:=weighted_le (List.range k) (FixedLaw.probability p a) (fun e=>laneAt (x.cash k e) j) (2^75)
      (fun e _=>Nat.le_of_lt (bounded_field (by decide) (child e) hj))
    have huge:=Nat.mul_lt_mul_of_pos_right mass (by decide : 0<2^75); omega
  have eq : increment n p a k x.localPrice (x.cash k)=pack 256 n (fun j=>laneAt x.localPrice j+
      FixedLaw.lower p a k (fun e=>laneAt (x.cash k e) j)) := by
    have law:=increment_eq (laneAt x.localPrice) (fun e=>laneAt (x.cash k e)) cap
    rw [bounded_pack localOk,show (fun e=>pack 256 n (laneAt (x.cash k e)))=x.cash k from funext (fun e=>bounded_pack (child e))] at law
    exact law
  unfold test at receipt; rw [eq,←bounded_pack targetOk] at receipt
  apply checked (fun j hj => Nat.lt_trans (bounded_field (by decide) targetOk hj) (by decide)) _ receipt idx
  intro j hj; have h:=cap j hj; have v:=bounded_field (by decide) localOk hj
  unfold FixedLaw.lower; apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_self ..) _) _
  exact Nat.lt_trans (Nat.add_lt_add v h) (by decide)

/-- Empty target columns require no numerical evaluation of their inputs. -/
def JetInputs.receipt (x : JetInputs) (n p a k : Nat) :=
  decide (x.target=0) || (x.header n k && x.test n p a k)

theorem JetInputs.receipt_at (x : JetInputs) {n p a k : Nat}
    (mass : ((List.range k).map (FixedLaw.probability p a)).sum<2^64)
    (proof : x.receipt n p a k=true) (i : Nat) (idx : i<n) :
    laneAt x.target i ≤ laneAt x.localPrice i + FixedLaw.lower p a k (fun e=>laneAt (x.cash k e) i) := by
  rcases Bool.or_eq_true_iff.mp proof with zero|checked
  · rw [of_decide_eq_true zero];simp [laneAt,digit]
  · obtain ⟨header,numeric⟩:=Bool.and_eq_true_iff.mp checked
    exact x.price_at mass header numeric i idx

/-- The child identities and the child price columns pass through the same two
bitsets. This lets a geometrically checked identity certify all price fields. -/
structure Links where
  depth : Nat
  parents : Nat
  children : Nat
  selected : Nat
  starts : Nat

def Links.apply (s : Links) (word : Nat) := route 256 (plan 256 s.depth s.parents s.selected s.starts) word

def Links.tag (s : Links) (i : Nat) := laneAt (s.apply (identities 256 s.children)) i

theorem Links.field (s : Links) (room : s.children<2^256) (word i : Nat) (seen : 0<s.tag i) :
    laneAt (s.apply word) i = laneAt word (s.tag i-1) := by
  unfold tag at seen ⊢
  rw [identities_eq (by decide : 0<256)] at seen ⊢
  exact route_lookup (plan_valid (by decide : 0<256) s.depth s.parents s.selected s.starts) room word i seen

end CoveringSystems.SavingLedger.PackedLanes.Batch
