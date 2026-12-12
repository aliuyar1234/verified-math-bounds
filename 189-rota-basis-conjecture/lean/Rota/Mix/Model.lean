import Rota.Mix.Cases
import Rota.Residual
import Rota.Repair.Rules

/-! Row, label and slot permutations for the two-row completion problem. -/
namespace Rota.Residual.Mix
open Set Function Fifteen.Repair
abbrev Slot := Fin 5
abbrev Side := Fin 2
abbrev Table := Slot → Matroid Ten
abbrev Scheme := Side → Slot → Slot

structure Labels where
  slot : Equiv.Perm Slot
  row : Equiv.Perm Side
  entry : Side → Equiv.Perm Slot

def Labels.act (l : Labels) (x : Ten) : Ten := (l.entry x.2 x.1,l.row x.2)
theorem Labels.inject (l : Labels) : Injective l.act := by
  rintro ⟨i,t⟩ ⟨j,u⟩ e
  obtain ⟨m,n⟩ := Prod.mk.inj e
  have eq : t = u := l.row.injective n
  subst u
  exact Prod.ext ((l.entry _).injective m) rfl

def Labels.thenOn (l b : Labels) : Labels where
  slot := b.slot.trans l.slot
  row := b.row.trans l.row
  entry t := (b.entry t).trans (l.entry (b.row t))

def Fits (Q : Table) (l : Labels) (p : Scheme) : Prop :=
  ∀ t j, (Q (l.slot j)).Indep {l.act (j,t),l.act (p t j,t)}

def read (w : Nat) : Scheme := fun t => decode (w >>> (15*t.val))

def flipRow (u : Nat) : Equiv.Perm Side :=
  if u.testBit 45 then Equiv.swap 0 1 else Equiv.refl _

def move (u : Nat) (t : Side) := decode (u >>> (15*(t.val+1)))
def slotMap (u : Nat) := decode u

def invertible (u : Nat) : Bool :=
  valid 0 u && valid 0 (u >>> 15) && valid 0 (u >>> 30)

theorem andB {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem asPerm {w : Nat} (h : valid 0 w) : Bijective (decode w) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  have x := List.all_eq_true.mp (andB (List.all_eq_true.mp h i
    (List.mem_finRange _))).2 j (List.mem_finRange _)
  simpa [e] using x

noncomputable def labels (u : Nat) (h : invertible u) : Labels where
  slot := Equiv.ofBijective (slotMap u) (asPerm (andB (andB h).1).1)
  row := flipRow u
  entry t := Equiv.ofBijective (move u t) (asPerm (by
    fin_cases t
    · exact (andB (andB h).1).2
    exact (andB h).2))

def samePair (x y a b : Slot) : Bool := x == a && y == b || x == b && y == a

def follows (p q : Scheme) (u : Nat) : Bool :=
  (List.finRange 2).all fun t => (List.finRange 5).all fun j =>
    samePair (move u t j) (move u t (q t j)) (slotMap u j) (p (flipRow u t) (slotMap u j))

theorem Fits.relabel {Q : Table} {l : Labels} {p q : Scheme} (f : Fits Q l p)
    {u : Nat} (h : invertible u) (a : follows p q u) :
    Fits Q (l.thenOn (labels u h)) q := by
  intro t j
  have e := List.all_eq_true.mp (List.all_eq_true.mp a t (List.mem_finRange _)) j
    (List.mem_finRange _)
  simp only [samePair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  change (Q (l.slot (slotMap u j))).Indep
    {l.act (move u t j,flipRow u t),l.act (move u t (q t j),flipRow u t)}
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]; exact f _ _
  rw [x,y,pair_comm]; exact f _ _

theorem Fits.reindex {Q : Table} {l : Labels} {p : Scheme} (f : Fits Q l p)
    (b : Equiv.Perm Slot) :
    Fits Q (l.thenOn ⟨b,Equiv.refl _,fun _ => b⟩) (fun t j => b.symm (p t (b j))) := by
  intro t j
  change (Q (l.slot (b j))).Indep {l.act (b j,t),l.act (b (b.symm (p t (b j))),t)}
  rw [b.apply_symm_apply]; exact f _ _

end Rota.Residual.Mix


/-! Exhaustive coverage of both doubled rows, allowing the two rows to exchange roles. -/
namespace Rota.Residual.Mix
open Function Fifteen.Repair

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem derangement_code (p : Equiv.Perm Slot) (ne : ∀ i, p i ≠ i) :
    ∃ w ∈ derangements, decode w = p := by
  have check : ∀ a b c d e : Slot, a ≠ 0 → b ≠ 1 → c ≠ 2 → d ≠ 3 → e ≠ 4 →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      (derangements.any fun w => decode w 0 == a && decode w 1 == b && decode w 2 == c &&
        decode w 3 == d && decode w 4 == e) = true := by decide +kernel
  have h := check _ _ _ _ _ (ne 0) (ne 1) (ne 2) (ne 3) (ne 4)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))
  obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  refine ⟨w,hw,funext fun i => ?_⟩
  fin_cases i <;> first | exact eq.2 | exact eq.1.2 | exact eq.1.1.2 | exact eq.1.1.1.2 | exact eq.1.1.1.1

theorem first_kind (p : Equiv.Perm Slot) (ne : ∀ i, p i ≠ i) :
    ∃ b : Equiv.Perm Slot, ∃ k ∈ kinds, ∀ j, b.symm (p (b j)) = decode k j := by
  have check : (derangements.all fun w => reduceFirst.any fun z =>
      z.1 == w && kinds.contains z.2.1 && valid 0 z.2.2 &&
      (List.finRange 5).all fun j =>
        decode w (decode z.2.2 j) == decode z.2.2 (decode z.2.1 j)) = true := by decide +kernel
  obtain ⟨w,hw,eq⟩ := derangement_code p ne
  obtain ⟨⟨a,k,u⟩,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp check w hw)
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at test
  obtain ⟨⟨⟨_,hk⟩,hu⟩,act⟩ := test
  let b := Equiv.ofBijective _ (asPerm hu)
  refine ⟨b,k,hk,fun j => ?_⟩
  apply b.injective
  rw [b.apply_symm_apply,← eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp act j (List.mem_finRange _))

def combine (a b : Nat) : Scheme := fun t => if t = 0 then decode a else decode b

theorem second_kind {Q : Table} {l : Labels} {a b : Nat} (ha : a ∈ kinds) (hb : b ∈ derangements)
    (f : Fits Q l (combine a b)) : ∃ w ∈ representatives, ∃ l', Fits Q l' (read w) := by
  have check : (kinds.all fun x => derangements.all fun y => reduceBoth.any fun s =>
    s.1 == x && s.2.1 == y && representatives.contains s.2.2.1 && invertible s.2.2.2 &&
    follows (combine x y) (read s.2.2.1) s.2.2.2) = true := by decide +kernel
  obtain ⟨⟨x,y,w,u⟩,_,test⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb)
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at test
  obtain ⟨⟨⟨_,hw⟩,hu⟩,act⟩ := test
  exact ⟨w,hw,_,f.relabel hu act⟩

theorem normalize_both {Q : Table} (normal : ∀ t, Normal Q t) :
    ∃ w ∈ representatives, ∃ l, Fits Q l (read w) := by
  choose a p hp using normal
  let l : Labels := ⟨Equiv.refl _,Equiv.refl _,a⟩
  have f : Fits Q l (fun t => p t) := fun t j => (hp t j).2
  obtain ⟨u,k,hk,hu⟩ := first_kind (p 0) (fun i => (hp _ i).1)
  let q := (u.trans (p 1)).trans u.symm
  have ne (i) : q i ≠ i := by
    intro e
    have hh := congrArg u e
    simp only [q,Equiv.trans_apply,Equiv.apply_symm_apply] at hh
    exact (hp 1 _).1 hh
  obtain ⟨z,hz,eq⟩ := derangement_code q ne
  have e : (fun t j => u.symm (p t (u j))) = combine k z := by
    funext t j
    fin_cases t
    · exact hu j
    exact congrFun eq.symm j
  have g := f.reindex u
  rw [e] at g
  exact second_kind hk hz g

end Rota.Residual.Mix


namespace Rota.Residual.Mix
open Set Fifteen Fifteen.Repair

abbrev Choice := Slot × Slot × Slot
def ordered (i j : Slot) := [min i j,max i j]
def markedPairs (w : Nat) : List Choice :=
  (List.finRange 5).flatMap fun j =>
    (ordered j (read w 0 j)).flatMap fun a =>
      (ordered j (read w 1 j)).map fun b => (j,a,b)

def flag (Q : Table) (l : Labels) (x : Choice) :=
  (Q (l.slot x.1)).Indep {l.act (x.2.1,0),l.act (x.2.2,1)}

noncomputable def points (Q : Table) (w : Nat) (l : Labels) :=
  number ((markedPairs w).map (flag Q l))

structure Minimum (Q : Table) (w : Nat) (l : Labels) : Prop where
  known : w ∈ representatives
  fit : Fits Q l (read w)
  best : ∀ v ∈ representatives, ∀ b, Fits Q b (read v) → cost w ≤ cost v
  lex : ∀ b, Fits Q b (read w) → points Q w l ≤ points Q w b

theorem minimize {Q : Table} (normal : ∀ t, Normal Q t) : ∃ w l, Minimum Q w l := by
  classical
  obtain ⟨v,hv,b,hb⟩ := normalize_both normal
  have ex : ∃ n, ∃ w ∈ representatives, (∃ l, Fits Q l (read w)) ∧ cost w = n :=
    ⟨_,v,hv,⟨b,hb⟩,rfl⟩
  obtain ⟨w,hw,⟨c,hc⟩,min⟩ := Nat.find_spec ex
  have hs : ∃ n, ∃ l, Fits Q l (read w) ∧ points Q w l = n := ⟨_,c,hc,rfl⟩
  obtain ⟨l,hl,least⟩ := Nat.find_spec hs
  exact ⟨w,l,hw,hl,fun v hv b hb => min.le.trans (Nat.find_min' ex ⟨v,hv,⟨b,hb⟩,rfl⟩),
    fun b hb => least.le.trans (Nat.find_min' hs ⟨b,hb,rfl⟩)⟩

/-- A proposed transfer to a cheaper representative needs only the new independent
pairs. The objective need not be recomputed under an unknown relabelling. -/
theorem Minimum.improve {Q : Table} {w : Nat} {l : Labels} (m : Minimum Q w l)
    (v u : Nat) (ok : representatives.contains v && decide (cost v < cost w) && invertible u)
    (fit : ∀ t j, (Q (l.slot (slotMap u j))).Indep
      {l.act (move u t j,flipRow u t),l.act (move u t (read v t j),flipRow u t)}) : False := by
  obtain ⟨⟨mem,lt⟩,inv⟩ : (v ∈ representatives ∧ cost v < cost w) ∧ invertible u := by
    simpa only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] using ok
  exact (not_le_of_gt lt) (m.best v mem (l.thenOn (labels u inv)) fit)

theorem Minimum.compare {Q : Table} {w : Nat} {l : Labels} (m : Minimum Q w l)
    {u : Nat} (h : invertible u) (a : follows (read w) (read w) u) :
    points Q w l ≤ points Q w (l.thenOn (labels u h)) :=
  m.lex _ (m.fit.relabel h a)

end Rota.Residual.Mix


namespace Rota.Residual.Mix
open Set Function Fifteen

def Complete (Q : Table) := ∃ p q : Equiv.Perm Slot, ∀ j, (Q j).eRk {(p j,0),(q j,1)} = 2

def location (i : Slot) (t : Side) := i.val + 5*t.val
def rowPair (x y : Slot) : Side → Slot := fun t => if t = 0 then x else y
def mixed (x y : Slot) := bit x.val ||| bit (y.val+5)

def Reached (Q : Table) (l : Labels) (n s : Nat) :=
  ∃ p : Side → Slot → Slot,
    (∀ t, InjOn (p t) {i | i.val < n}) ∧
    (∀ t i, i.val < n → s.testBit (location (p t i) t)) ∧
    ∀ i, i.val < n → flag Q l (i,p 0 i,p 1 i)

variable {Q : Table} {l : Labels} {s : Nat}

theorem start (Q : Table) (l : Labels) : Reached Q l 0 0 :=
  ⟨fun _ => id,fun _ => injective_id.injOn,fun _ _ lt => (Nat.not_lt_zero _ lt).elim,
    fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem advance (j x y : Slot) (h : Reached Q l j.val s)
    (fresh : s &&& mixed x y = 0) (good : flag Q l (j,x,y)) :
    Reached Q l (j.val+1) (s ||| mixed x y) := by
  obtain ⟨p,inj,mem,ok⟩ := h
  let q (t : Side) (i : Slot) := if i = j then rowPair x y t else p t i
  have hit (t : Side) : (mixed x y).testBit (location (rowPair x y t) t) = true := by
    fin_cases t <;> simp [mixed,location,rowPair,bit,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  have unused (t : Side) (i : Slot) (lt : i.val < j.val) : rowPair x y t ≠ p t i := by
    intro eq
    have m := hit t
    rw [eq] at m
    have bad : (s &&& mixed x y).testBit (location (p t i) t) = true := by
      simp only [Nat.testBit_and,mem t i lt,m,Bool.and_self]
    simp [fresh] at bad
  have less {i : Slot} (a : i.val < j.val+1) (b : i ≠ j) : i.val < j.val :=
    lt_of_le_of_ne (Nat.le_of_lt_succ a) (fun e => b (Fin.ext e))
  refine ⟨q,?_,?_,?_⟩
  · intro t i hi k hk eq
    change i.val < j.val+1 at hi
    change k.val < j.val+1 at hk
    unfold q at eq
    split_ifs at eq with a b c
    · exact a.trans b.symm
    · exact (unused t k (less hk b) eq).elim
    · exact (unused t i (less hi a) eq.symm).elim
    exact inj t (less hi a) (less hk c) eq
  · intro t i hi
    rw [Nat.testBit_or,Bool.or_eq_true]
    unfold q
    split
    · exact .inr (hit t)
    next ne => exact .inl (mem t i (less hi ne))
  intro i hi
  by_cases e : i = j
  · subst i; simpa [q,rowPair] using good
  simp only [q,ite_eq_right e]
  exact ok i (less hi e)

theorem finish (h : Reached Q l 5 s) : Complete Q := by
  obtain ⟨p,inj,_,ok⟩ := h
  have bi (t) : Bijective (p t) := Finite.injective_iff_bijective.mp
    (fun i k e => inj t (show i.val < 5 from i.isLt) (show k.val < 5 from k.isLt) e)
  let a (t) := l.slot.symm.trans ((Equiv.ofBijective _ (bi t)).trans (l.entry t))
  have ind (j : Slot) : (Q j).Indep {(a 0 j,l.row 0),(a 1 j,l.row 1)} := by
    have m := ok (l.slot.symm j) (l.slot.symm j).isLt
    unfold flag at m
    dsimp only at m
    rw [l.slot.apply_symm_apply] at m
    exact m
  have r (j : Slot) : (Q j).eRk {(a 0 j,l.row 0),(a 1 j,l.row 1)} = 2 := by
    rw [(ind j).eRk_eq_encard,encard_pair (fun e => (by decide : (0:Side) ≠ 1)
      (l.row.injective (congrArg Prod.snd e)))]
  have ne := l.row.injective.ne (by decide : (0:Side) ≠ 1)
  have pair : ∀ i j : Side, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  rcases pair _ _ ne with e|e
  · exact ⟨a 0,a 1,fun j => by simpa only [e.1,e.2] using r j⟩
  exact ⟨a 1,a 0,fun j => by rw [pair_comm]; simpa only [e.1,e.2] using r j⟩

end Rota.Residual.Mix


namespace Rota.Residual.Mix
open Set Function Fifteen Matroid

def addr (x : Ten) := location x.1 x.2
def pts (s : Nat) : Set Ten := {x | s.testBit (addr x)}
def bits (s : Nat) := (List.range 10).filter s.testBit
def size (s : Nat) := (bits s).length

theorem addr_lt (x : Ten) : addr x < 10 := by unfold addr location; omega
theorem addr_inj : Injective addr := by
  intro a b e
  unfold addr location at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem allbits {x : Nat} (h : x < 10) : ∃ a : Ten, addr a = x :=
  ⟨(⟨x%5,by omega⟩,⟨x/5,by omega⟩),by dsimp [addr,location]; omega⟩

theorem union_pts (s t) : pts (s ||| t) = pts s ∪ pts t := by
  ext; simp [pts,Nat.testBit_or]

theorem single (x : Ten) : pts (bit (addr x)) = {x} := by
  ext y
  simp [pts,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,addr_inj.eq_iff,eq_comm]

theorem mono_pts {s t} (e : sub s t) : pts s ⊆ pts t := by
  have eq : pts s ∩ pts t = pts s := by
    rw [← show pts (s &&& t) = pts s ∩ pts t by ext; simp [pts,Nat.testBit_and]]
    rw [beq_iff_eq.mp e]
  exact inter_eq_left.mp eq

theorem size_pts (s) : (pts s).ncard = size s := by
  have eq : (↑(bits s).toFinset : Set Nat) = addr '' pts s := by
    ext i
    simp only [Finset.mem_coe,List.mem_toFinset,bits,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨hi,m⟩
      obtain ⟨x,rfl⟩ := allbits hi
      exact ⟨x,m,rfl⟩
    rintro ⟨x,m,rfl⟩; exact ⟨addr_lt _,m⟩
  have ne : (bits s).Nodup := List.nodup_range.filter _
  rw [size,← List.toFinset_card_of_nodup ne,← ncard_coe_finset,eq,ncard_image_of_injective _ addr_inj]

theorem code_mem (l : List Nat) (i : Nat) : (code l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [code]
  | cons a l ih =>
    change (bit a ||| code l).testBit i = true ↔ _
    simp only [Nat.testBit_or,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := a)]

def masks (s k : Nat) := ((bits s).sublistsLen k).map code

theorem subset_code {X : Set Ten} {s : Nat} (h : X ⊆ pts s) :
    ∃ t ∈ masks s X.ncard, pts t = X := by
  classical
  let u := (bits s).filter fun n => decide (n ∈ addr '' X)
  have he : (↑u.toFinset : Set Nat) = addr '' X := by
    ext n
    simp only [u,bits,Finset.mem_coe,List.mem_toFinset,List.mem_filter,List.mem_range,
      decide_eq_true_eq,and_iff_right_iff_imp]
    rintro ⟨x,hx,rfl⟩
    exact ⟨addr_lt x,h hx⟩
  have nodup : u.Nodup := List.nodup_range.filter _ |>.filter _
  have len : u.length = X.ncard := by
    rw [← List.toFinset_card_of_nodup nodup,← ncard_coe_finset,he,ncard_image_of_injective _ addr_inj]
  refine ⟨code u,List.mem_map.mpr ⟨u,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,rfl⟩,?_⟩
  ext a
  change (code u).testBit (addr a) = true ↔ _
  rw [code_mem,← List.mem_toFinset,← Finset.mem_coe,he,addr_inj.mem_set_image]

noncomputable def rank (M : Matroid Ten) (s : Nat) := (M.eRk (pts s)).toNat

theorem cast_rank (M : Matroid Ten) (s : Nat) : (rank M s : ℕ∞) = M.eRk (pts s) :=
  ENat.natCast_toNat (eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))

theorem ind_iff (M : Matroid Ten) (s : Nat) : M.Indep (pts s) ↔ size s ≤ rank M s := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,← size_pts,(Set.toFinite _).cast_ncard_eq]
  exact ⟨fun h => h.eRk_eq_encard.ge,
    (M.isRkFinite_of_finite (Set.toFinite _)).indep_of_encard_le_eRk⟩

theorem monotone (M : Matroid Ten) {s t : Nat} (h : sub s t) : rank M s ≤ rank M t := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,cast_rank]
  exact M.eRk_mono (mono_pts h)

theorem threshold (M : Matroid Ten) {k s : Nat} (h : k ≤ rank M s) :
    ∃ t ∈ masks s k, k ≤ rank M t := by
  obtain ⟨B,hB⟩ := M.exists_isBasis' (pts s)
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,hB.eRk_eq_encard] at h
  obtain ⟨X,hx,sz⟩ := exists_subset_encard_eq h
  obtain ⟨t,mt,eq⟩ := subset_code (hx.trans hB.subset)
  have eqk : X.ncard = k := by rw [← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,sz]
  rw [eqk] at mt
  refine ⟨t,mt,?_⟩
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,eq,(hB.indep.subset hx).eRk_eq_encard,sz]

end Rota.Residual.Mix


namespace Rota.Residual.Mix
open Set Function Fifteen Matroid

structure Model (w : Nat) where
  R : Matroid Ten
  Q : Table
  l : Labels
  rows : ∀ t, R.Indep (side t)
  bd : ∀ j, (Q j).eRank ≤ 2
  quot : Quotients R Q
  cap : Capacity R Q
  opt : Minimum Q w l
  bad : ¬ Complete Q

def ix (j : Nat) : Slot := ⟨j%5,by omega⟩
def designated (w : Nat) (t : Side) (j : Slot) :=
  bit (location j t) ||| bit (location (read w t j) t)

namespace Model
variable {w : Nat} (m : Model w)

noncomputable def base := m.R.comap m.l.act
noncomputable def slot (j : Nat) := (m.Q (m.l.slot (ix j))).comap m.l.act

theorem ix_val (i : Slot) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem bound (j s) : rank (m.slot j) s ≤ 2 := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rank,slot,eRk_comap]
  exact ((m.Q _).eRk_le_eRank _).trans (m.bd _)

theorem marked (j : Nat) (t : Side) : (m.slot j).Indep (pts (designated w t (ix j))) := by
  have eq (a : Slot) : pts (bit (location a t)) = {(a,t)} := single (a,t)
  apply comap_indep_iff.mpr
  refine ⟨?_,m.l.inject.injOn⟩
  rw [designated,union_pts,eq,eq,union_singleton,pair_comm,image_insert_eq,image_singleton]
  exact m.opt.fit t _

theorem pure (s : Nat) (h : sub s 31 || sub s 992) : m.base.Indep (pts s) := by
  have a : ∃ t, pts s ⊆ side t := by
    rcases (Bool.or_eq_true _ _).mp h with h|h
    · refine ⟨0,(mono_pts h).trans ?_⟩
      rintro ⟨i,t⟩ ht
      have test : ∀ i : Slot, ∀ t : Side, (31:Nat).testBit (location i t) = true → t = 0 := by decide
      exact ⟨i,Prod.ext rfl (test i t ht).symm⟩
    refine ⟨1,(mono_pts h).trans ?_⟩
    rintro ⟨i,t⟩ ht
    have test : ∀ i : Slot, ∀ t : Side, (992:Nat).testBit (location i t) = true → t = 1 := by decide
    exact ⟨i,Prod.ext rfl (test i t ht).symm⟩
  obtain ⟨t,ht⟩ := a
  apply comap_indep_iff.mpr
  refine ⟨(m.rows (m.l.row t)).subset ?_,m.l.inject.injOn⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,rfl⟩ := ht hx
  exact ⟨m.l.entry t i,rfl⟩

theorem capacity {s : Nat} (hi : m.base.Indep (pts s)) :
    2 * size s ≤ ∑ j : Slot, rank (m.slot j.val) s := by
  have cap := m.cap (m.l.act '' pts s) (Set.toFinite _)
  have he := hi.eRk_eq_encard
  rw [base,eRk_comap,← (Set.toFinite _).cast_ncard_eq,size_pts] at he
  rw [he,ENat.toNat_natCast,← Equiv.sum_comp m.l.slot] at cap
  simp only [slot,ix_val,rank,eRk_comap]
  exact cap

theorem rise {s t j k : Nat} (sub' : sub t s) (sz : size s ≤ size t + 1)
    (hi : m.base.Indep (pts t)) (lo : ¬ k ≤ rank (m.slot j) t) (up : k ≤ rank (m.slot j) s) :
    m.base.Indep (pts s) := by
  have ineq : rank (m.slot j) s + rank m.base t ≤ rank (m.slot j) t + rank m.base s := by
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,cast_rank,cast_rank,cast_rank,cast_rank]
    simp only [slot,base,eRk_comap]
    exact m.quot _ _ _ (image_mono (mono_pts sub'))
  rw [ind_iff] at hi ⊢
  omega

theorem pair_flag (j x y : Slot) :
    2 ≤ rank (m.slot j.val) (mixed x y) ↔ flag m.Q m.l (j,x,y) := by
  have a : pts (bit x.val) = {(x,0)} := single (x,0)
  have b : pts (bit (y.val+5)) = {(y,1)} := single (y,1)
  have e : pts (mixed x y) = {(x,0),(y,1)} := by
    rw [mixed,union_pts,a,b,union_singleton,pair_comm]
  have sz : size (mixed x y) = 2 := by
    rw [← size_pts,e,ncard_pair (fun he => (by decide : (0:Side) ≠ 1) (congrArg Prod.snd he))]
  rw [← sz,← ind_iff,e,slot,ix_val,comap_indep_iff,and_iff_left m.l.inject.injOn,
    image_insert_eq,image_singleton]
  rfl

end Model

theorem finite_of_exclusion (elim : ∀ w ∈ representatives, Model w → False) : FiniteCompletion := by
  intro R Q _ rows bd quot cap normal
  by_contra hn
  obtain ⟨w,l,m⟩ := minimize normal
  exact elim w m.known ⟨R,Q,l,rows,bd,quot,cap,m,hn⟩

end Rota.Residual.Mix
