import CoveringSystems.SavingDivisorCatalogue
import CoveringSystems.SavingWordCounts

namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits
open PackedLanes PackedLanes.Arithmetic WordCounts

private theorem append_digit (B n : Nat) (f : Nat→Nat) :
    encode B (n+1) f=encode B n f+B^n*f n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    change f 0+B*encode B (n+1) (fun i=>f (i+1))=f 0+B*encode B n (fun i=>f (i+1))+B^(n+1)*f (n+1)
    rw [ih,Nat.pow_succ,Nat.mul_add];ac_rfl

private theorem balance (req : Nat→Nat) (w n : Nat) :
    (radix-1)*pack 16 n (fun i=>count req w (i+1))+pack 16 n (fun i=>present w (req (i+1)))=
      radix^n*count req w n := by
  induction n with
  | zero => simp [pack,encode,count]
  | succ n ih =>
    unfold pack at ih ⊢
    rw [append_digit radix n (fun i=>count req w (i+1)),append_digit radix n (fun i=>present w (req (i+1))),Nat.mul_add]
    let a:=present w (req (n+1))
    let c:=count req w n
    have grow : count req w (n+1)=c+a := rfl
    have front : (radix-1)*(radix^n*(c+a))=radix^n*((radix-1)*(c+a)) := by ac_rfl
    rw [grow,front]
    rw [show ∀ x y z u : Nat, x+y+(z+u)=(x+z)+(y+u) by intros;ac_rfl,ih]
    change radix^n*c+(radix^n*((radix-1)*(c+a))+radix^n*a)=radix^(n+1)*(c+a)
    rw [←Nat.mul_add,←Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
    congr 1;change c+(65535*(c+a)+a)=65536*(c+a);omega

/-- Multiplication by the geometric series computes all divisor prefix counts. -/
theorem prefix_product (req : Nat→Nat) (w n : Nat) :
    (pack 16 n (fun i=>present w (req (i+1)))*units 16 n)%radix^n =
      pack 16 n (fun i=>count req w (i+1))%radix^n := by
  let F:=pack 16 n (fun i=>present w (req (i+1)))
  let P:=pack 16 n (fun i=>count req w (i+1))
  let U:=units 16 n
  let T:=count req w n
  have bal : (radix-1)*P+F=radix^n*T := balance req w n
  have geom : (radix-1)*U+1=radix^n := by
    dsimp [U];rw [units_eq (by decide : 0<16),Nat.mul_comm];exact repunit_identity (by decide) n
  have identity : radix^n*P+F*U = P+radix^n*(T*U) := by
    calc
      _ = ((radix-1)*U+1)*P+F*U := by rw [geom]
      _ = P+((radix-1)*P+F)*U := by simp only [Nat.add_mul,Nat.one_mul];ac_rfl
      _ = _ := by rw [bal,Nat.mul_assoc]
  have modulo:=congrArg (fun z=>z%radix^n) identity
  simpa only [Nat.mul_add_mod_self_left,Nat.add_mul_mod_self_left] using modulo

def plane (req : Nat→Nat) (j n : Nat) :=
  pack 16 n (fun i=>if (req (i+1)).testBit j then 0 else 1)

def allowed (bits n : Nat) (planes : Nat→Nat) : Nat→Nat
  | 0 => units 16 n
  | j+1 => let old:=allowed bits n planes j
           if bits.testBit j then old else old &&& planes j

private def agreed (x a k : Nat) := ∀ j, j<k → a.testBit j=true → x.testBit j=true

private instance (x a k : Nat) : Decidable (agreed x a k) :=
  inferInstanceAs (Decidable (∀ j, j<k → a.testBit j=true → x.testBit j=true))

private theorem agreed_succ (x a k : Nat) :
    agreed x a (k+1) ↔ agreed x a k ∧ (a.testBit k=true → x.testBit k=true) := by
  constructor
  · intro h;exact ⟨fun i hi=>h i (by omega),h k (by omega)⟩
  · rintro ⟨l,r⟩ i hi v;by_cases last : i=k
    · subst i;exact r v
    · exact l i (by omega) v

private theorem allowed_pack (req : Nat→Nat) (x n k : Nat) :
    allowed x n (fun j=>plane req j n) k = pack 16 n (fun i=>if agreed x (req (i+1)) k then 1 else 0) := by
  induction k with
  | zero =>
    rw [allowed,units_eq (by decide : 0<16)];apply encode_eq;intro i _
    simp [agreed]
  | succ k ih =>
    rw [allowed,ih]
    by_cases yes : x.testBit k=true
    · rw [ite_eq_left yes];apply encode_eq;intro i _;simp [agreed_succ,yes]
    · rw [ite_eq_right yes,plane,and_pack]
      · apply encode_eq;intro i _;simp only [agreed_succ,yes]
        cases (req (i+1)).testBit k <;> by_cases ok : agreed x (req (i+1)) k <;> simp [ok]
      · intro i _;split <;> decide
      · intro i _;split <;> decide

theorem computed_fields (req : Nat→Nat) (x n k : Nat) (known : ∀ i, i<n → req (i+1)<2^k) :
    allowed x n (fun j=>plane req j n) k=pack 16 n (fun i=>present x (req (i+1))) := by
  rw [allowed_pack];apply encode_eq;intro i hi
  have test : agreed x (req (i+1)) k ↔ x &&& req (i+1)=req (i+1) := by
    rw [subset_bits];constructor
    · intro h j seen
      by_cases inside : j<k
      · exact h j inside seen
      · have lim:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤j)
        have on:=Nat.ge_two_pow_of_testBit seen;have cap:=known i hi;omega
    · exact fun h j _ yes=>h j yes
  simp only [present,test]

def countWord (bits n x : Nat) (planes : Nat→Nat) :=
  (allowed x n planes bits*units 16 n)%radix^n

theorem countWord_eq (req : Nat→Nat) (x n k : Nat) (planes : Nat→Nat)
    (table : ∀ j, j<k → planes j=plane req j n) (known : ∀ i, i<n → req (i+1)<2^k) :
    countWord k n x planes=pack 16 n (fun i=>count req x (i+1))%radix^n := by
  have agree (t : Nat) (ht : t≤k) : allowed x n planes t=allowed x n (fun j=>plane req j n) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [allowed,allowed,ih (by omega),table t (by omega)]
  unfold countWord;rw [agree k (Nat.le_refl _),computed_fields req x n k known,prefix_product]

end CoveringSystems.SavingLedger.RoughStage.DivisorBits
