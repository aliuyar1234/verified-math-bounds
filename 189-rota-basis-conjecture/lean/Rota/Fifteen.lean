import Rota.Nine
import Rota.FiniteLists

/-! Local rules on the fifteen positions of three columns.
Column 0 occupies bits 0 through 4, column 1 bits 5 through 9,
and column 2 bits 10 through 14. -/
namespace Rota.Fifteen
open Resolution Nine

abbrev Test := Nat → Prop
def bit (i : Nat) := 1 <<< i
def sub (s t : Nat) : Bool := s &&& t == s
def oneRow (s : Nat) : Bool :=
  sub s 1057 || sub s 2114 || sub s 4228 || sub s 8456 || sub s 16912

def marked (s : Nat) : Bool := oneRow s || sub s 992 || sub s 30 || sub s 29

def col (s : Nat) : Bool :=
  let a := s &&& 31
  let b := (s >>> 5) &&& 31
  let c := s >>> 10
  (a ||| b ||| c) == 31 && (a &&& b ||| a &&& c ||| b &&& c) == 0

def pack3 (s t u : Nat) : Bool :=
  col s && col t && col u && (s ||| t ||| u) == 32767

def rowCt (s i : Nat) := (s >>> i) % 2 + (s >>> (5+i)) % 2 + (s >>> (10+i)) % 2

def dense (s t i j k : Nat) : Bool :=
  i < j && j < k && k < 5 && 1 ≤ t && t ≤ 3 &&
  rowCt s i == t && rowCt s j == t && rowCt s k == t

def code (l : List Nat) := l.foldr (fun i a => bit i ||| a) 0
def subsets (s t : Nat) : List Nat :=
  (((List.range 15).filter s.testBit).sublistsLen t).map code

structure Laws (I : Test) : Prop where
  known : ∀ s, marked s → I s
  mono : ∀ s t, sub s t → I t → I s
  aug : ∀ s x y z, x < 15 → y < 15 → x ≠ y → s &&& (bit x ||| bit y) = 0 →
    I (s ||| bit x ||| bit y) → I (s ||| bit z) →
    I (s ||| bit z ||| bit x) ∨ I (s ||| bit z ||| bit y)
  spread : ∀ s t i j k, dense s t i j k → ∃ u ∈ subsets s (t+1), I u

def Blocked (I : Test) := ∀ s t u x, pack3 s t u → Nat.testBit u x → I s → I t → ¬ I (u ^^^ bit x)
  -- A deletion is used only at a set bit of u, as ensured below by the caller.

def atom (w i : Nat) := if i < 8192 then (w >>> (15*i)) &&& 32767 else i - 8192
def value (I : Test) (w : Nat) (g : Test) (i : Nat) :=
  if atom w i = 0 then g i else I (atom w i)
def inputOK (w i : Nat) : Bool := atom w i != 0 && (i < 8192 || marked (atom w i))
def minus (i : Nat) := if i < 8192 then 1 <<< (2*i+1) else 0

variable (I : Test) (w : Nat) (g : Test) (L : Laws I)

include L in
theorem assumeBit (i : Nat) (hi : inputOK w i) {c : Nat}
    (h : I (atom w i) → Holds (value I w g) c) : Holds (value I w g) (minus i ||| c) := by
  by_cases a : I (atom w i)
  · exact right (h a)
  simp only [inputOK,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq] at hi
  have lt := hi.2.resolve_right (fun k => a (L.known _ k))
  apply left
  refine ⟨2*i+1,by simp [minus,lt,Nat.one_shiftLeft],?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,show (2*i+1)/2=i by omega,
    show (2*i+1)%2=1 by omega]
  simpa [value,hi.1] using a

theorem conclude (i : Nat) (hi : atom w i ≠ 0) (h : I (atom w i)) :
    Holds (value I w g) (pos i) := yes (by simpa [value,hi] using h)

def downOK (w a b : Nat) : Bool :=
  inputOK w a && atom w b != 0 && sub (atom w b) (atom w a)

include L in
theorem down (a b : Nat) (h : downOK w a b) :
    Holds (value I w g) (minus a ||| pos b) := by
  simp only [downOK,Bool.and_eq_true,bne_iff_ne] at h
  exact assumeBit I w g L _ h.1.1 fun ha => conclude I w g _ h.1.2 (L.mono _ _ h.2 ha)

def upOK (w a b c d s x y z : Nat) : Bool :=
  inputOK w a && inputOK w b && atom w c != 0 && atom w d != 0 &&
  x < 15 && y < 15 && x != y && s &&& (bit x ||| bit y) == 0 &&
  atom w a == (s ||| bit x ||| bit y) && atom w b == (s ||| bit z) &&
  atom w c == (s ||| bit z ||| bit x) && atom w d == (s ||| bit z ||| bit y)

include L in
theorem up (a b c d s x y z : Nat) (h : upOK w a b c d s x y z) :
    Holds (value I w g) (minus a ||| (minus b ||| (pos c ||| pos d))) := by
  simp only [upOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hx⟩,hy⟩,ne⟩,hz⟩,ea⟩,eb⟩,ec⟩,ed⟩ := h
  apply assumeBit I w g L a ha; intro ia
  apply assumeBit I w g L b hb; intro ib
  rw [ea] at ia
  rw [eb] at ib
  rcases L.aug s x y z hx hy ne hz ia ib with H|H
  · exact left (conclude I w g _ hc (ec.symm ▸ H))
  exact right (conclude I w g _ hd (ed.symm ▸ H))

def blockOK (w a b c u x : Nat) : Bool :=
  inputOK w a && inputOK w b && inputOK w c && pack3 (atom w a) (atom w b) u &&
  u.testBit x && atom w c == (u ^^^ bit x)

include L in
theorem block (B : Blocked I) (a b c u x : Nat) (h : blockOK w a b c u x) :
    Holds (value I w g) (minus a ||| (minus b ||| (minus c ||| 0))) := by
  simp only [blockOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hp⟩,ht⟩,ec⟩ := h
  apply assumeBit I w g L a ha; intro ia
  apply assumeBit I w g L b hb; intro ib
  apply assumeBit I w g L c hc; intro ic
  rw [ec] at ic
  exact (B _ _ _ _ hp ht ia ib ic).elim

def lookup (v i : Nat) := (v >>> (13*i)) &&& 8191
def coverOK (w v c s t i j k : Nat) : Bool :=
  dense s t i j k && ((subsets s (t+1)).zipIdx.all fun p =>
    let b := lookup v p.2
    atom w b != 0 && atom w b == p.1 && (c &&& pos b) == pos b)

include L in
theorem cover (v c s t i j k : Nat) (h : coverOK w v c s t i j k) : Holds (value I w g) c := by
  simp only [coverOK,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨u,hu,iu⟩ := L.spread _ _ _ _ _ h.1
  obtain ⟨m,hm⟩ := List.mem_iff_get.mp hu
  have mem : (u,m.val) ∈ (subsets s (t+1)).zipIdx := by
    rw [← hm]
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp)
  obtain ⟨⟨hn,he⟩,subc⟩ := h.2 _ mem
  obtain ⟨b,hb,hv⟩ := conclude I w g _ hn (he.symm ▸ iu)
  rw [← subc,Nat.testBit_and] at hb
  exact ⟨b,(Bool.and_eq_true _ _).mp hb |>.1,hv⟩

end Rota.Fifteen

namespace Rota.Fifteen
open Resolution Nine

def literal (v : Test) (n : Nat) : Prop :=
  if n.testBit 0 then ¬ v (n >>> 1) else v (n >>> 1)

def disj (v : Test) : List Nat → Prop
  | [] => False
  | n :: ns => literal v n ∨ disj v ns

def maskOf : List Nat → Nat
  | [] => 0
  | n :: ns => bit n ||| maskOf ns

theorem clause (v : Test) (l : List Nat) (h : disj v l) : Holds v (maskOf l) := by
  induction l with
  | nil => exact False.elim h
  | cons n ns ih =>
    rw [maskOf]
    rcases (show literal v n ∨ disj v ns from h) with hp|hq
    · exact left ⟨n,by simp [bit,Nat.one_shiftLeft],hp⟩
    exact right (ih hq)

theorem flip (v : Test) (n : Nat) : literal v (n ^^^ 1) ↔ ¬ literal v n := by
  unfold literal
  rw [Nat.testBit_xor,Nat.shiftRight_xor_distrib,show (1:Nat).testBit 0 = true from rfl,
    show (1:Nat) >>> 1 = 0 from rfl,Nat.xor_zero]
  cases n.testBit 0 <;> simp

theorem gateL (v : Test) (i a b : Nat) (h : v i = (literal v a ∨ literal v b)) :
    Holds v (bit (a ^^^ 1) ||| pos i) := by
  by_cases ha : literal v a
  · exact right (yes (h.mpr (.inl ha)))
  exact left ⟨_,by simp [bit,Nat.one_shiftLeft],(flip v a).mpr ha⟩

theorem gateR (v : Test) (i a b : Nat) (h : v i = (literal v a ∨ literal v b)) :
    Holds v (bit (b ^^^ 1) ||| pos i) :=
  gateL v i b a (h.trans (propext or_comm))

theorem gateOut (v : Test) (i a b : Nat) (h : v i = (literal v a ∨ literal v b)) :
    Holds v (bit (2*i+1) ||| (bit a ||| bit b)) := by
  by_cases hi : v i
  · apply right
    rcases h.mp hi with ha|hb
    · exact left ⟨a,by simp [bit,Nat.one_shiftLeft],ha⟩
    · exact right ⟨b,by simp [bit,Nat.one_shiftLeft],hb⟩
  apply left
  refine ⟨2*i+1,by simp [bit,Nat.one_shiftLeft],?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,show (2*i+1)/2=i by omega,
    show (2*i+1)%2=1 by omega]
  exact hi

end Rota.Fifteen
