import Init
namespace CrossingLemma.Disk

abbrev Arc := Nat × Nat
abbrev Multiplicity := Fin 24 → BitVec 2
abbrev Count := BitVec 6

def alternates (u v : Arc) : Bool :=
  (u.1 < v.1 && v.1 < u.2 && u.2 < v.2) || (v.1 < u.1 && u.1 < v.2 && v.2 < u.2)

def cores : List Arc := [(0,6),(2,8),(4,10)]

def family (core : Arc) : List Arc := ((List.range 12).flatMap fun a =>
  ((List.range 12).filterMap fun b => if a < b then some (a,b) else none)).filter fun e =>
    alternates e core && cores.countP (alternates e) == 1

def arcs : List Arc := cores.flatMap family

theorem arc_table : arcs =
    [(1,10),(1,11),(2,10),(2,11),(4,7),(4,8),(5,7),(5,8),
     (0,3),(0,4),(1,3),(1,4),(6,9),(6,10),(7,9),(7,10),
     (0,8),(0,9),(2,5),(2,6),(3,5),(3,6),(8,11),(9,11)] := by decide

def internal (e : Arc) := e.1 % 2 == 0 && e.2 % 2 == 0

def triples (c : Arc) := (family c).flatMap fun a => (family c).flatMap fun b =>
  (family c).filterMap fun d =>
    if 12*a.1+a.2 ≤ 12*b.1+b.2 ∧ 12*b.1+b.2 ≤ 12*d.1+d.2 ∧ (a = b → internal a = false) ∧ (b = d → internal b = false)
    then some (a,b,d) else none

theorem triple_counts : cores.map (fun c => (triples c).length) = [104,104,104] := by decide

abbrev Ports := BitVec 6
abbrev Triple := Arc × Arc × Arc

def arcPorts (e : Arc) : Ports :=
  (if e.1%2 = 1 then 1 <<< (e.1/2) else 0) ||| (if e.2%2 = 1 then 1 <<< (e.2/2) else 0)

structure Group where
  arcs : List Arc
  counted : List Arc
  used : Ports
  twice : Ports
  deriving DecidableEq

def addPort (u : Ports × Ports) (e : Arc) : Ports × Ports :=
  let v := arcPorts e
  (u.1 ||| v,u.2 ||| (u.1 &&& v))

def mkGroup (t : Triple) (skipIdx : Option Nat) : Group :=
  let a := [t.1,t.2.1,t.2.2]
  let keep := match skipIdx with | none => a | some i => a.eraseIdx i
  let ports := keep.foldl addPort (0,0)
  ⟨a,keep,ports.1,ports.2⟩

def groups (k : Nat) (shared : Bool) : List Group :=
  (triples (cores[k]!)).flatMap fun t =>
    if shared then (([t.1,t.2.1,t.2.2].zipIdx.filter fun (e,_) => !internal e).map fun (_,i) => mkGroup t (some i)).eraseDups
    else [mkGroup t none]

inductive Atom where
  | valid
  | port (i : Nat)
  | multiple (i : Nat)
  | present (e : Arc)
  | exterior (e : Arc)
  | hits (e : Arc) (k : Nat)
  deriving DecidableEq

def readAtom (g : Group) : Atom → Bool
  | .valid => true
  | .port i => g.used.getLsbD i
  | .multiple i => g.twice.getLsbD i
  | .present e => g.arcs.contains e
  | .exterior e => !internal e && g.counted.contains e
  | .hits e k => decide (k ≤ g.arcs.countP (alternates e))

/-- The same positive Boolean formulas can be read one configuration at a
time or one bit for each configuration. -/
structure Logic (α : Type) where
  yes : α
  no : α
  both : α → α → α
  either : α → α → α

def boolLogic : Logic Bool := ⟨true,false,(· && ·),(· || ·)⟩
def natLogic (width : Nat) : Logic Nat := ⟨2^width-1,0,(· &&& ·),(· ||| ·)⟩

abbrev Read (α : Type) := Fin 3 → Atom → α

def Logic.any (l : Logic α) (xs : List α) := xs.foldr l.either l.no

def Logic.atLeast (l : Logic α) : Nat → List α → α
  | 0, _ => l.yes
  | _+1, [] => l.no
  | k+1, x::xs => l.either (l.both x (l.atLeast k xs)) (l.atLeast (k+1) xs)

def anyCore (l : Logic α) (r : Read α) (a : Atom) :=
  l.either (r 0 a) (l.either (r 1 a) (r 2 a))

def twicePort (l : Logic α) (r : Read α) (i : Nat) :=
  l.either (anyCore l r (.multiple i)) (l.atLeast 2 [r 0 (.port i),r 1 (.port i),r 2 (.port i)])

/-- Three groups contribute between zero and three forced crossings apiece. -/
def hitsAtLeast (l : Logic α) (r : Read α) (e : Arc) (k : Nat) :=
  l.any ((List.range 4).flatMap fun a => ((List.range 4).filterMap fun b =>
    let c := k-(a+b)
    if a+b ≤ k && c ≤ 3 then some (l.both (r 0 (.hits e a))
      (l.both (r 1 (.hits e b)) (r 2 (.hits e c)))) else none))

def portList (l : Logic α) (r : Read α) :=
  (List.range 6).map fun i => anyCore l r (.port i)

def overflow (l : Logic α) (r : Read α) :=
  l.any (arcs.map fun e => l.both (anyCore l r (.present e)) (hitsAtLeast l r e 5))

def strong (l : Logic α) (r : Read α) :=
  l.any (arcs.map fun e => l.both (anyCore l r (.exterior e)) (hitsAtLeast l r e 2))

def bonus (l : Logic α) (r : Read α) :=
  l.either (strong l r) (l.atLeast 2 ((List.range 6).map (twicePort l r)))

def good (l : Logic α) (shared : Bool) (r : Read α) :=
  l.either (overflow l r) (l.both (l.atLeast (if shared then 1 else 2) (portList l r))
    (l.either (l.atLeast (if shared then 3 else 4) (portList l r)) (bonus l r)))

structure Morph (l : Logic α) (s : Logic β) (f : α → β) : Prop where
  yes : f l.yes = s.yes
  no : f l.no = s.no
  both : ∀ a b, f (l.both a b) = s.both (f a) (f b)
  either : ∀ a b, f (l.either a b) = s.either (f a) (f b)

theorem Morph.any {l : Logic α} {s : Logic β} {f : α → β} (h : Morph l s f) (xs) :
    f (l.any xs) = s.any (xs.map f) := by
  induction xs with
  | nil => exact h.no
  | cons x xs ih => change f (l.either x (l.any xs)) = _; rw [h.either,ih]; rfl

theorem Morph.atLeast {l : Logic α} {s : Logic β} {f : α → β} (h : Morph l s f) (k xs) :
    f (l.atLeast k xs) = s.atLeast k (xs.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> first | exact h.yes | exact h.no
  | cons x xs ih =>
    cases k with
    | zero => exact h.yes
    | succ k => simp only [Logic.atLeast,List.map_cons,h.either,h.both,ih]

theorem Morph.hits {l : Logic α} {s : Logic β} {f : α → β} (h : Morph l s f) (r : Read α) (e k) :
    f (hitsAtLeast l r e k) = hitsAtLeast s (fun i a => f (r i a)) e k := by
  unfold hitsAtLeast; rw [h.any]
  congr 1
  simp [List.map_flatMap,List.map_filterMap,h.both]

theorem Morph.map_good {l : Logic α} {s : Logic β} {f : α → β} (h : Morph l s f) (sh : Bool) (r : Read α) :
    f (good l sh r) = good s sh (fun i a => f (r i a)) := by
  unfold good overflow portList bonus strong twicePort anyCore
  simp only [h.either,h.both,h.any,h.atLeast,h.hits,List.map_map,Function.comp_def,List.map_cons,List.map_nil]

def reader (a b c : Group) : Read Bool := fun i =>
  if i = 0 then readAtom a else if i = 1 then readAtom b else readAtom c

theorem logic_enough (l : List Bool) (k : Nat) :
    boolLogic.atLeast k l = decide (k ≤ l.count true) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons b bs ih =>
    cases k with
    | zero => simp [Logic.atLeast,boolLogic]
    | succ k =>
      change (boolLogic.both b (boolLogic.atLeast k bs) || boolLogic.atLeast (k+1) bs) = _
      rw [ih,ih]; cases b <;> simp [boolLogic] <;> omega
end CrossingLemma.Disk
