import Rota.TwoCounts

/-! Extending the common fifteen-position rules to a single dependent column. -/
namespace Rota.Fifteen.Repair
open Resolution Nine Initial Two

def fixed (d s : Nat) : Bool :=
  marked s || sub s 31744 || (List.range d).any (fun i => sub s (31 ^^^ bit i))

structure Frame (d : Nat) (I : Test) : Prop where
  common : Laws I
  donor : I 31744
  deletions : ∀ i, i < d → I (31 ^^^ bit i)
  bad : ¬ I 31
  circuit : ¬ I (bit d - 1)

def Stuck (I : Test) : Prop := ∀ s t u, pack3 s t u → I s → I t → ¬ I u

def allowed (d w i : Nat) : Bool := atom w i != 0 && (i < 8192 || fixed d (atom w i))

variable (I : Test) (d w : Nat) (g : Test) (L : Frame d I)

include L in
theorem assumeLit (i : Nat) (hi : allowed d w i) {c : Nat}
    (h : I (atom w i) → Holds (value I w g) c) : Holds (value I w g) (minus i ||| c) := by
  by_cases a : I (atom w i)
  · exact right (h a)
  have ok : inputOK w i := by
    simp only [allowed,inputOK,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq] at hi ⊢
    refine ⟨hi.1,?_⟩
    rcases hi.2 with lt|fix
    · exact .inl lt
    simp only [fixed,Bool.or_eq_true,List.any_eq_true,List.mem_range] at fix
    rcases fix with (m|m)|⟨j,hj,m⟩
    · exact .inr m
    · exact (a (L.common.mono _ _ m L.donor)).elim
    exact (a (L.common.mono _ _ m (L.deletions _ hj))).elim
  exact assumeBit I w g L.common i ok h

def validAug (d w a b c e s x y z : Nat) : Bool :=
  allowed d w a && allowed d w b && atom w c != 0 && atom w e != 0 &&
  x < 15 && y < 15 && x != y && s &&& (bit x ||| bit y) == 0 &&
  atom w a == (s ||| bit x ||| bit y) && atom w b == (s ||| bit z) &&
  atom w c == (s ||| bit z ||| bit x) && atom w e == (s ||| bit z ||| bit y)

include L in
theorem augment (a b c e s x y z : Nat) (h : validAug d w a b c e s x y z) :
    Holds (value I w g) (minus a ||| (minus b ||| (pos c ||| pos e))) := by
  simp only [validAug,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hx⟩,hy⟩,ne⟩,hz⟩,ea⟩,eb⟩,ec⟩,ed⟩ := h
  apply assumeLit I d w g L a ha; intro ia
  apply assumeLit I d w g L b hb; intro ib
  rw [ea] at ia
  rw [eb] at ib
  rcases L.common.aug s x y z hx hy ne hz ia ib with H|H
  · exact left (conclude I w g _ hc (ec.symm ▸ H))
  exact right (conclude I w g _ hd (ed.symm ▸ H))

def fullOK (d w a b c : Nat) : Bool :=
  allowed d w a && allowed d w b && allowed d w c &&
  pack3 (atom w a) (atom w b) (atom w c)

include L in
theorem full (B : Stuck I) (a b c : Nat) (h : fullOK d w a b c) :
    Holds (value I w g) (minus a ||| (minus b ||| (minus c ||| 0))) := by
  simp only [fullOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hp⟩ := h
  apply assumeLit I d w g L a ha; intro ia
  apply assumeLit I d w g L b hb; intro ib
  apply assumeLit I d w g L c hc; intro ic
  exact (B _ _ _ hp ia ib ic).elim

/- Compare a fixed list of twenty replacement tests from left to right. -/
def targets : List (Color × Color) :=
  [(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1),
   (2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,0),(4,1),(4,2),(4,3)]
def test (i j : Color) : Nat := (992 ^^^ bit (5+i.val)) ||| bit j.val
def tests (I : Test) (p : Color → Color) :=
  targets.map (fun x => I (test (p x.1) (p x.2)))

noncomputable def number : List Prop → ℕ
  | [] => 0
  | a :: as => wt a * 2 ^ as.length + number as

theorem limit (l : List Prop) : number l < 2 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    rw [number,List.length_cons,Nat.pow_succ]
    unfold wt; split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

def Optimal (d : Nat) (I : Test) : Prop :=
  ∀ p : Equiv.Perm Color, (∀ i, (p i).val < d ↔ i.val < d) →
    number (tests I id) ≤ number (tests I p)

def decode (w : Nat) (i : Color) : Color := ⟨(w >>> (3*i.val) % 8) % 5,by omega⟩
def valid (d w : Nat) : Bool :=
  (List.finRange 5).all fun i =>
    (decide ((decode w i).val < d) == decide (i.val < d)) &&
    (List.finRange 5).all fun j => (decode w i != decode w j || i == j)

def leading (v : Test) (s : Nat) := s = 2 ∨ literal v s

def Cmp (v : Test) (s : Nat) (xs ys : List Nat) : Prop :=
  leading v s → number (xs.map v) ≤ number (ys.map v)

theorem beginCmp (opt : Optimal d I) (u : Nat) (xs ys : List Nat) (hu : valid d u)
    (hx : xs.map (value I w g) = tests I id) (hy : ys.map (value I w g) = tests I (decode u)) :
    Cmp (value I w g) 2 xs ys := by
  have inv (i : Color) := (List.all_eq_true.mp hu) i (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_decide,List.all_eq_true,
    List.mem_finRange,true_implies,Bool.or_eq_true,bne_iff_ne] at inv
  have inj : Function.Injective (decode u) := fun i j he => ((inv i).2 j).resolve_left (not_not.mpr he)
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  intro _
  rw [hx,hy]
  exact opt p (fun i => (inv i).1)

variable (v : Test) (s x y : Nat) (xs ys : List Nat)

theorem firstBit (a : Cmp v s (x::xs) (y::ys)) (n : xs.length = ys.length) :
    leading v s → v x → v y := by
  intro l hx
  by_contra hy
  have c := a l
  simp only [List.map_cons,number,List.length_map,n,wt,hx,hy,ite_true,ite_false,
    Nat.one_mul,Nat.zero_mul] at c
  have b := limit (ys.map v)
  rw [List.length_map] at b
  omega

theorem nextBit (a : Cmp v s (x::xs) (y::ys)) (n : xs.length = ys.length) (s' : Nat)
    (h : leading v s' → leading v s ∧ (v y → v x)) : Cmp v s' xs ys := by
  intro k
  obtain ⟨l,hxy⟩ := h k
  have hx := propext (Iff.intro (firstBit v s x y xs ys a n l) hxy)
  have c := a l
  simp only [List.map_cons,number,List.length_map,n,hx] at c
  exact Nat.le_of_add_le_add_left c

theorem keep (a : Cmp v s (x::xs) (x::ys)) (n : xs.length = ys.length) : Cmp v s xs ys :=
  nextBit v s x x xs ys a n s fun h => ⟨h,id⟩

theorem setFirst (a : Cmp v 2 (x::xs) (y::ys)) (n : xs.length = ys.length)
    (i : Nat) (large : decide (1 < i) = true) (e : v i = (¬ v y ∨ v x)) : Cmp v (2*i) xs ys := by
  apply nextBit v 2 x y xs ys a n
  intro h
  refine ⟨.inl rfl,?_⟩
  rcases h with bad|h
  · simp only [decide_eq_true_eq] at large; omega
  have he : v i := by simpa [literal,Nat.testBit_zero,Nat.shiftRight_eq_div_pow,
    Nat.pow_one] using h
  exact fun hy => (e.mp he).resolve_left (not_not.mpr hy)

end Rota.Fifteen.Repair

namespace Rota.Fifteen.Repair
open Resolution Nine

variable (v : Test) (s x y : Nat) (xs ys : List Nat)

theorem setNext (a : Cmp v s (x::xs) (y::ys)) (n : xs.length = ys.length)
    (i j : Nat) (e : v i = (¬ v y ∨ v x)) (e' : v j = (literal v (s ^^^ 1) ∨ ¬ v i)) :
    Cmp v (2*j+1) xs ys := by
  apply nextBit v s x y xs ys a n
  intro h
  rcases h with bad|h
  · omega
  have hn : ¬ v j := by
    unfold literal at h
    rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
      show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega] at h
    exact h
  rw [e',flip,e] at hn
  exact ⟨.inr (by grind),by grind⟩

theorem setRev (a : Cmp v s (x::xs) (y::ys)) (n : xs.length = ys.length)
    (i j : Nat) (e : v i = (¬ v y ∨ v x)) (e' : v j = (¬ v i ∨ literal v (s ^^^ 1))) :
    Cmp v (2*j+1) xs ys :=
  setNext v s x y xs ys a n i j e (e'.trans (propext or_comm))

theorem reject (a : Cmp v s (x::xs) (y::ys)) (n : xs.length = ys.length) :
    Holds v ((if s = 2 then 0 else bit (s ^^^ 1)) ||| (bit (2*x+1) ||| pos y)) := by
  by_cases lead : leading v s
  · apply right
    by_cases h : v x
    · exact right (yes (firstBit v s x y xs ys a n lead h))
    apply left
    refine ⟨2*x+1,by simp [bit,Nat.one_shiftLeft],?_⟩
    rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
      show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]
    exact h
  apply left
  have ne : s ≠ 2 := fun e => lead (.inl e)
  simp only [ne,ite_false]
  exact ⟨s ^^^ 1,by simp [bit,Nat.one_shiftLeft],(flip v _).mpr (fun e => lead (.inr e))⟩

end Rota.Fifteen.Repair
