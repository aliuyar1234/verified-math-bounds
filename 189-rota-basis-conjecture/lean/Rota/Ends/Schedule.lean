import Rota.Fifteen

/-! Scheduling three labelled bases of rank four. Each row permutation has
four two-bit entries. An orientation chooses an outgoing label at each row. -/
namespace Rota.Ends
open Resolution Fifteen

abbrev Row := Fin 3
abbrev Col := Fin 4
abbrev Order := Fin 8
abbrev Values := Nat → Nat
def atCol (u : Nat) (i : Row) (j : Col) : Col := ⟨(u >>> (8*i.val+2*j.val)) % 4,by omega⟩
def valid (u : Nat) : Bool := (List.finRange 3).all fun i =>
  (List.finRange 4).all fun a => (List.finRange 4).all fun b =>
    atCol u i a != atCol u i b || a == b
def cell (u : Nat) (i : Row) (j : Col) := bit (4*i.val + (atCol u i j).val)
def triple (u : Nat) (j : Col) := cell u 0 j ||| cell u 1 j ||| cell u 2 j
def outCol (o : Order) (i : Row) : Col := if o.val.testBit i.val then 3 else 2
def inCol (o : Order) (i : Row) : Col := if o.val.testBit i.val then 2 else 3
def edge (u : Nat) (o : Order) (i : Row) :=
  cell u i (outCol o i) ||| cell u (i+1) (inCol o (i+1))
def proper (r : Values) (u : Nat) :=
  3 ≤ r (triple u 0) ∧ 3 ≤ r (triple u 1) ∧ 4 ≤ r (triple u 0 ||| triple u 1)
def spans (r : Values) (u : Nat) (o : Order) (i : Row) :=
  4 ≤ r (edge u o i ||| edge u o (i+2))
def good (r : Values) (u : Nat) (o : Order) :=
  proper r u ∧ spans r u o 0 ∧ spans r u o 1 ∧ spans r u o 2
def special (r : Values) (u : Nat) (o : Order) :=
  (∃ i, r (triple u 0 ||| edge u o i) < 4 ∧ r (triple u 1 ||| edge u o i) < 4) ∨
    ∃ (i : Row) (a b : Nat) (j k : Col), (j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0) ∧
      (∃ x y, a = bit x ∧ b = bit y) ∧ edge u o i = a ||| b ∧
      r (triple u j ||| a) < 4 ∧ 4 ≤ r (triple u k ||| a) ∧ 4 ≤ r (triple u j ||| b)
def Schedule (r : Values) := ∃ u, valid u ∧ ∃ o, good r u o
def Flexible (r : Values) := ∃ u, valid u ∧
  ((∃ o, good r u o ∧ special r u o) ∨ ∀ o, good r u o)
def standard := 0xe4e4e4

def pop (s : Nat) := Nine.pop s + (s / 8 % 2)
def ct (s i : Nat) := pop (s >>> (4*i))
def low (s : Nat) := max (ct s 0) (max (ct s 1) (ct s 2))
def size (s : Nat) := ct s 0 + ct s 1 + ct s 2
def balanced (s : Nat) : Bool := ct s 0 == ct s 1 && ct s 1 == ct s 2 &&
  (ct s 0 == 1 || ct s 0 == 2)

structure Laws (r : Values) : Prop where
  lower : ∀ s, low s ≤ r s
  mono : ∀ s t, sub s t → r s ≤ r t
  step : ∀ s x, r (s ||| bit x) ≤ r s + 1
  square : ∀ s t, r (s ||| t) + r (s &&& t) ≤ r s + r t
  erase : ∀ s, size s = 5 → 4 ≤ r s → ∃ x : Fin 12, s.testBit x.val ∧ 4 ≤ r (s ^^^ bit x.val)
  apart : ∀ s, balanced s → ct s 0 + 1 ≤ r s

def Matched (r : Values) := ∀ i, i < 4 → ∀ j, j = 4 ∨ j = 8 →
  4 ≤ r ((15 ^^^ bit i) ||| bit (j+i))

def Block (first : Bool) (r : Values) := if first then Matched r ∧ ¬ Schedule r
  else good r standard 0 ∧ ¬ Flexible r

def codeAt (key i : Nat) := (key >>> (30*i)) % (1 <<< 30)
def order (n : Nat) : Order := ⟨n % 8,by omega⟩
def valn (r : Values) (key i : Nat) :=
  let v := codeAt key i
  if v.testBit 28 then ¬ good r (v % (1 <<< 24)) (order (v >>> 24))
  else if v.testBit 27 then ¬ proper r (v % (1 <<< 24))
  else v % 8 ≤ r (v >>> 3)

def ante (key c i s k : Nat) : Bool :=
  if i = 1 then k ≤ low s else
  c.testBit (2*i+1) && codeAt key i == s*8+k && s < 4096 && k < 8
def consq (key c i s k : Nat) : Bool :=
  c.testBit (2*i) && codeAt key i == s*8+k && s < 4096 && k < 8

variable (r : Values) (key : Nat) (L : Laws r) {first : Bool}
    (B : Block first r) {c i s k : Nat}

theorem memNeg {v : Test} (hn : ¬ Holds v c) (h : c.testBit (2*i+1)) : v i := by
  by_contra x
  apply hn
  refine ⟨2*i+1,h,?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  exact x

theorem memPos {v : Test} (hn : ¬ Holds v c) (h : c.testBit (2*i)) : ¬ v i := by
  intro x
  apply hn
  refine ⟨2*i,h,?_⟩
  simpa [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one] using x

theorem rankVar (eq : codeAt key i = s*8+k) (hs : s < 4096) (hk : k < 8) :
    valn r key i ↔ k ≤ r s := by
  have b (j : Nat) (hj : 27 ≤ j) : (s*8+k).testBit j = false :=
    Nat.testBit_lt_two_pow (by
      have : 2^27 ≤ (2:Nat)^j := Nat.pow_le_pow_right (by decide) hj
      omega)
  simp only [valn,eq,b _ (le_refl 27),b _ (by decide : 27 ≤ 28),Bool.false_eq_true,ite_false,
    Nat.shiftRight_eq_div_pow,show 2^3 = 8 from rfl,show (s*8+k)%8=k by omega,show (s*8+k)/8=s by omega]

include L in
theorem yesRank (hn : ¬ Holds (valn r key) c) (ha : ante key c i s k) : k ≤ r s := by
  unfold ante at ha
  split at ha
  · exact (of_decide_eq_true ha).trans (L.lower s)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  exact (rankVar r key ha.1.1.2 ha.1.2 ha.2).mp (memNeg hn ha.1.1.1)

theorem noRank (hn : ¬ Holds (valn r key) c) (ha : consq key c i s k) : r s < k := by
  simp only [consq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  exact lt_of_not_ge (mt (rankVar r key ha.1.1.2 ha.1.2 ha.2).mpr (memPos hn ha.1.1.1))

include L in
theorem monotone (c a b s t k l : Nat)
    (h : ante key c a s k && consq key c b t l && sub s t && decide (l ≤ k)) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact (not_le_of_gt (noRank r key hn h.1.1.2))
    (h.2.trans ((yesRank r key L hn h.1.1.1).trans (L.mono _ _ h.1.2)))

include L in
theorem step (c a b s x k : Nat)
    (h : ante key c a (s ||| bit x) (k+1) && consq key c b s k) :
    Holds (valn r key) c := by
  by_contra hn
  obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
  exact (not_le_of_gt (noRank r key hn hb))
    (Nat.le_of_succ_le_succ ((yesRank r key L hn ha).trans (L.step s x)))

include L in
theorem square (c a b d e s t k : Nat)
    (h : ante key c a (s ||| t) (k+1) && ante key c b (s &&& t) k &&
      consq key c d s (k+1) && consq key c e t (k+1)) : Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true] at h
  have := L.square s t
  have := yesRank r key L hn h.1.1.1
  have := yesRank r key L hn h.1.1.2
  have := noRank r key hn h.1.2
  have := noRank r key hn h.2
  omega

include L in
theorem erase (c a s u : Nat)
    (h : ante key c a s 4 && size s == 5 && (List.finRange 12).all fun x =>
      !s.testBit x.val || consq key c ((u >>> (14*x.val)) % 16384) (s ^^^ bit x.val) 4) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at h
  obtain ⟨x,hx,ge⟩ := L.erase _ h.1.2 (yesRank r key L hn h.1.1)
  exact (not_le_of_gt (noRank r key hn ((h.2 x (List.mem_finRange _)).resolve_left (by simp [hx])))) ge

include L in
theorem apart (c a s : Nat) (h : balanced s && consq key c a s (ct s 0 + 1)) :
    Holds (valn r key) c := by
  by_contra hn
  obtain ⟨test,ha⟩ := (Bool.and_eq_true _ _).mp h
  exact (not_le_of_gt (noRank r key hn ha)) (L.apart _ test)

end Rota.Ends

namespace Rota.Ends
open Resolution Fifteen

def hit (key c i u : Nat) (o : Order) : Bool :=
  c.testBit (2*i) && codeAt key i == ((1 <<< 28) + (o.val <<< 24) + u) && u < (1 <<< 24)

variable (r : Values) (key : Nat) {c i u : Nat} {o : Order}

theorem actual (hn : ¬ Holds (valn r key) c) (h : hit key c i u o) : good r u o := by
  simp only [hit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have no := memPos hn h.1.1
  have eq : codeAt key i = 268435456 + o.val * 16777216 + u := by
    rw [h.1.2,Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have lt : u < 16777216 := h.2
  have top : (codeAt key i).testBit 28 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,eq]
    apply decide_eq_true
    change (268435456 + o.val * 16777216 + u) / 268435456 % 2 = 1
    omega
  have e : codeAt key i % (1 <<< 24) = u := by
    rw [eq]; change _ % 16777216 = u
    omega
  have oe : order (codeAt key i >>> 24) = o := by
    apply Fin.ext
    rw [eq,Nat.shiftRight_eq_div_pow]
    change (268435456 + o.val * 16777216 + u) / 16777216 % 8 = o.val
    omega
  simpa only [valn,top,ite_true,e,oe,not_not] using no

theorem properGate (c a b d i : Nat)
    (test : (c.testBit (2*i+1) && c.testBit (2*a+1) && c.testBit (2*b+1) && c.testBit (2*d+1)) ||
      (c.testBit (2*i) && (c.testBit (2*a) || c.testBit (2*b) || c.testBit (2*d))))
    (eq : valn r key i = (¬ (valn r key a ∧ valn r key b ∧ valn r key d))) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,Bool.or_eq_true] at test
  rcases test with ⟨⟨⟨hi,ha⟩,hb⟩,hd⟩|⟨hi,alt⟩
  · exact (eq.mp (memNeg hn hi)) ⟨memNeg hn ha,memNeg hn hb,memNeg hn hd⟩
  have imp := memPos hn hi
  rw [eq,not_not] at imp
  rcases alt with (h|h)|h
  · exact memPos hn h imp.1
  · exact memPos hn h imp.2.1
  exact memPos hn h imp.2.2

theorem goodGate (c a b d e i u : Nat)
    (test : (c.testBit (2*i+1) && c.testBit (2*a) && c.testBit (2*b+1) &&
      c.testBit (2*d+1) && c.testBit (2*e+1)) ||
      (c.testBit (2*i) && (c.testBit (2*a+1) || c.testBit (2*b) || c.testBit (2*d) || c.testBit (2*e))))
    (eq : valn r key i = (¬ (proper r u ∧ valn r key b ∧ valn r key d ∧ valn r key e)))
    (ea : valn r key a = (¬ proper r u)) : Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,Bool.or_eq_true] at test
  rcases test with ⟨⟨⟨⟨hi,ha⟩,hb⟩,hd⟩,he⟩|⟨hi,alt⟩
  · have p := memPos hn ha
    rw [ea,not_not] at p
    exact (eq.mp (memNeg hn hi)) ⟨p,memNeg hn hb,memNeg hn hd,memNeg hn he⟩
  have imp := memPos hn hi
  rw [eq,not_not] at imp
  rcases alt with ((h|h)|h)|h
  · exact (ea.mp (memNeg hn h)) imp.1
  · exact memPos hn h imp.2.1
  · exact memPos hn h imp.2.2.1
  exact memPos hn h imp.2.2.2

section First
variable (B : Block true r)
include B

theorem pivot (c a i j : Nat)
    (h : i < 4 && (j == 4 || j == 8) && consq key c a ((15 ^^^ bit i) ||| bit (j+i)) 4) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have p : Matched r ∧ ¬ Schedule r := B
  exact (not_le_of_gt (noRank r key hn h.2)) (p.1 i h.1.1 j h.1.2)

theorem noSchedule (c a u z : Nat) (h : valid u && hit key c a u (order z)) :
    Holds (valn r key) c := by
  by_contra hn
  obtain ⟨v,m⟩ := (Bool.and_eq_true _ _).mp h
  have p : Matched r ∧ ¬ Schedule r := B
  exact p.2 ⟨u,v,_,actual r key hn m⟩
end First

section Second
variable (B : Block false r)
include B

theorem fixedStart (c a : Nat) (h : c.testBit (2*a+1)) (e : valn r key a = (¬ good r standard 0)) :
    Holds (valn r key) c := by
  by_contra hn
  have p : good r standard 0 ∧ ¬ Flexible r := B
  exact (e.mp (memNeg hn h)) p.1

theorem noShared (c a b d u z j : Nat)
    (h : valid u && hit key c a u (order z) &&
      consq key c b (triple u 0 ||| edge u (order z) ⟨j%3,by omega⟩) 4 &&
      consq key c d (triple u 1 ||| edge u (order z) ⟨j%3,by omega⟩) 4) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true] at h
  have p : good r standard 0 ∧ ¬ Flexible r := B
  exact p.2 ⟨u,h.1.1.1,.inl ⟨_,actual r key hn h.1.1.2,.inl
    ⟨_,noRank r key hn h.1.2,noRank r key hn h.2⟩⟩⟩

def col (j : Nat) : Col := ⟨j%4,by omega⟩

theorem noCross (L : Laws r) (c a b d e u z i x y j k : Nat)
    (h : valid u && hit key c a u (order z) && ((col j == 0 && col k == 1) || (col j == 1 && col k == 0)) &&
      edge u (order z) ⟨i%3,by omega⟩ == (bit x ||| bit y) &&
      consq key c b (triple u (col j) ||| bit x) 4 &&
      ante key c d (triple u (col k) ||| bit x) 4 &&
      ante key c e (triple u (col j) ||| bit y) 4) :
    Holds (valn r key) c := by
  by_contra hn
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu,ha⟩,jk⟩,edgeEq⟩,hb⟩,hd⟩,he⟩ := h
  have p : good r standard 0 ∧ ¬ Flexible r := B
  exact p.2 ⟨u,hu,.inl ⟨_,actual r key hn ha,.inr
    ⟨_,_,_,_,_,jk,⟨x,y,rfl,rfl⟩,edgeEq,noRank r key hn hb,yesRank r key L hn hd,yesRank r key L hn he⟩⟩⟩

theorem noEight (c u data : Nat) (h : valid u && (List.finRange 8).all fun o =>
    hit key c ((data >>> (14*o.val)) % 16384) u o) : Holds (valn r key) c := by
  by_contra hn
  obtain ⟨hu,m⟩ := (Bool.and_eq_true _ _).mp h
  have p : good r standard 0 ∧ ¬ Flexible r := B
  exact p.2 ⟨u,hu,.inr fun o => actual r key hn (List.all_eq_true.mp m o (List.mem_finRange _))⟩
end Second
end Rota.Ends
