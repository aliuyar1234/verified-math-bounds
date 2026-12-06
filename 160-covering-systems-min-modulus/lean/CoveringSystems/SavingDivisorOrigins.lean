import CoveringSystems.SavingDivisorBits

namespace CoveringSystems.SavingLedger.RoughStage.DivisorBits
open DivisorModel Census.Summary Core PrimeIndex

private theorem extended {ds : List Nat} (p d e : Nat) :
    d ∈ extend p ds e ↔ ∃ z∈ds, ∃ i≤e, d=z*p^i := by
  induction e with
  | zero => simp [extend]
  | succ e ih =>
    rw [extend,List.mem_append,ih]
    constructor
    · rintro (⟨z,h,i,le,equal⟩|new)
      · exact ⟨z,h,i,by omega,equal⟩
      · obtain ⟨z,h,rfl⟩:=List.mem_map.mp new;exact ⟨z,h,e+1,Nat.le_refl _,rfl⟩
    · rintro ⟨z,h,i,le,rfl⟩
      by_cases last : i=e+1
      · exact Or.inr (List.mem_map.mpr ⟨z,h,by rw [last]⟩)
      · exact Or.inl ⟨z,h,i,by omega,rfl⟩

private theorem power_divisor {p : Nat} (prime : IsPrime p) (e d : Nat) :
    d ∣ p^e ↔ ∃ i≤e, d=p^i := by
  induction e generalizing d with
  | zero => simp
  | succ e ih =>
    constructor
    · intro h;rw [Nat.pow_succ] at h
      obtain ⟨x,y,hx,hy,rfl⟩:=Nat.dvd_mul.mp h
      obtain ⟨i,le,rfl⟩:=(ih x).mp hx
      rcases prime.divisors y hy with rfl|rfl
      · exact ⟨i,by omega,Nat.mul_one _⟩
      · exact ⟨i+1,by omega,(Nat.pow_succ ..).symm⟩
    · rintro ⟨i,le,rfl⟩;exact Nat.pow_dvd_pow p le

theorem history_membership {ps n ds} (h : History ps n ds)
    (pr : ∀ q∈ps, IsPrime q) (d : Nat) : d∈ds ↔ d∣n := by
  induction h generalizing d with
  | start => simp
  | @advance ps n ds old p e ih =>
    have early (q : Nat) (hq : q∈ps) := pr q (List.mem_append_left [p] hq)
    have prime:=pr p (by simp)
    rw [extended,Nat.dvd_mul]
    constructor
    · rintro ⟨z,hz,i,le,rfl⟩
      exact ⟨z,p^i,(ih early z).mp hz,Nat.pow_dvd_pow p le,rfl⟩
    · rintro ⟨z,y,hz,hy,rfl⟩
      obtain ⟨i,le,rfl⟩:=(power_divisor prime e y).mp hy
      exact ⟨z,(ih early z).mpr hz,i,le,rfl⟩

private theorem upto_succ (ds : List Nat) (m : Nat) :
    upTo ds (m+1)=upTo ds m+ds.count (m+1) := by
  unfold upTo;induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases small : d≤m
    · have h : d≤m+1 := by omega
      have ne : d≠m+1 := by omega
      simp [small,h,ne,ih,Nat.add_comm,Nat.add_left_comm]
    · by_cases eq : d=m+1
      · subst d;simp [ih,Nat.add_assoc]
      · have large : ¬d≤m+1 := by omega
        simp [small,large,eq,ih]

def common (powers : Nat→Nat) (bits : Nat) : Nat→Nat
  | 0 => 1
  | j+1 => if bits.testBit j then (powers j).lcm (common powers bits j) else common powers bits j

theorem common_dvd (powers : Nat→Nat) (bits n k : Nat) :
    common powers bits k ∣ n ↔ ∀ i, i<k → bits.testBit i=true → powers i ∣ n := by
  induction k with
  | zero => simp [common]
  | succ k ih =>
    have split : (∀ i, i<k+1 → bits.testBit i=true → powers i ∣ n) ↔
        (bits.testBit k=true → powers k ∣ n) ∧ (∀ i, i<k → bits.testBit i=true → powers i ∣ n) := by
      exact ⟨fun h=>⟨h k (by omega),fun i hi=>h i (by omega)⟩,fun ⟨a,b⟩ i hi v=>by
        by_cases last : i=k
        · subst i;exact a v
        · exact b i (by omega) v⟩
    rw [split,common];cases bits.testBit k <;> simp [Nat.lcm_dvd_iff,ih]

theorem present_divisor {powers : Nat→Nat} {word n k need d : Nat}
    (bits : ∀ i, i<k → (word.testBit i=true ↔ powers i ∣ n))
    (short : need<2^k) (table : common powers need k=d) :
    present word need=if d∣n then 1 else 0 := by
  have eq : word &&& need=need ↔ d∣n := by
    rw [←table,common_dvd,subset_bits]
    constructor
    · intro h i hi yes;exact (bits i hi).mp (h i yes)
    · intro h i yes
      have hi : i<k := by
        by_cases small : i<k
        · exact small
        · have above : k≤i := by omega
          have pow:=Nat.pow_le_pow_right (by decide : 0<2) above
          have mass:=Nat.ge_two_pow_of_testBit yes;omega
      exact (bits i hi).mpr (h i hi yes)
  simp only [present,eq]

def code (powers : Nat→Nat) (n : Nat) : Nat→Nat
  | 0 => 0
  | i+1 => let old:=code powers n i; if powers i∣n then old ||| 2^i else old

theorem code_bit (powers : Nat→Nat) (n k i : Nat) :
    (code powers n k).testBit i=true ↔ i<k ∧ powers i∣n := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code];by_cases divides : powers k∣n
    · rw [ite_eq_left divides,Nat.testBit_or,Bool.or_eq_true,ih]
      by_cases last : i=k
      · subst i;simp [divides,Nat.testBit_two_pow_self]
      · simp only [Nat.testBit_two_pow_of_ne (Ne.symm last),Bool.false_eq_true,or_false];omega
    · rw [ite_eq_right divides,ih];by_cases last : i=k
      · subst i;simp [divides]
      · omega

/-- Every retained threshold at a smooth terminal key follows from one mask of
divisibility answers for prime powers and the shared least-common-multiple table. -/
theorem origin {req powers : Nat→Nat} {word n cut k ps ds}
    (hist : History ps n ds) (pr : ∀ p∈ps,IsPrime p) (reg : Regular 29 ds)
    (bits : ∀ i, i<k → (word.testBit i=true ↔ powers i∣n))
    (catalogue : ∀ d, 0<d → d≤cut → req d<2^k ∧ common powers (req d) k=d)
    (m : Nat) (inside : m≤cut) : upTo ds m=count req word m := by
  induction m with
  | zero => exact no_small_at_zero reg.positive
  | succ m ih =>
    obtain ⟨short,table⟩:=catalogue (m+1) (by omega) inside
    rw [upto_succ,ih (by omega),count,present_divisor bits short table,reg.unique.count]
    simp only [history_membership hist pr]

end CoveringSystems.SavingLedger.RoughStage.DivisorBits
