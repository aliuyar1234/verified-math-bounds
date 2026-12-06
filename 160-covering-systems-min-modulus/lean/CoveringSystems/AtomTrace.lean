import CoveringSystems.AtomBank

namespace CoveringSystems.HeightAtoms
open DivisorModel PrimeStage

structure Checked (g : Geometry) (old new : Nat → Nat) (p a : Nat) where
  k : Nat
  weights : Nat
  small : k≤60
  exactWeights : checkWeights p a k weights=true
  accepted : checkCells g old new k weights 0 g.size=true

inductive Trace (g : Geometry) : (Nat → Nat) → List (Nat × Nat) → (Nat → Nat) → Prop where
  | nil (s) : Trace g s [] s
  | cons {r s z p a xs} : Checked g r s p a → Trace g s xs z → Trace g r ((p,a)::xs) z

theorem Trace.append (h : Trace g r xs s) (k : Trace g s ys z) : Trace g r (xs++ys) z := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem Trace.sound (t : Trace g old xs result) (linked : Linked g) (pre bs : List PrimeStage)
    (matchList : bs.map (fun b => (b.prime,(R4.caps b.prime).val))=xs)
    (stages : ∀ b ∈ bs, 60 ≤ b.depth ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000)
    (prev : Good g old pre) : Good g result (pre++bs) := by
  induction t generalizing pre bs with
  | nil =>
    cases bs with
    | nil => simpa only [List.append_nil] using prev
    | cons => simp at matchList
  | @cons r s z p a xs step tail ih =>
    cases bs with
    | nil => simp at matchList
    | cons b bs =>
      obtain ⟨eq,eqs⟩ := List.cons.inj matchList
      obtain ⟨eqp,eqa⟩ := Prod.mk.inj eq
      subst p; subst a
      obtain ⟨depth,cap⟩ := stages b (by simp)
      have good := row_valid g linked prev b (Nat.le_of_lt_succ (R4.caps b.prime).isLt) cap
        step.small (by have := step.small; omega) step.exactWeights step.accepted
      have hh := ih (pre++[b]) bs eqs (fun q hq => stages q (by simp [hq])) good
      simpa only [List.append_assoc,List.singleton_append] using hh

def linkRange (g : Geometry) (lo len : Nat) := (List.range' lo len).all (checkLink g)

theorem linkSplit (g : Geometry) (lo a b : Nat) :
    linkRange g lo (a+b)=(linkRange g lo a && linkRange g (lo+a) b) := by
  unfold linkRange; rw [← List.range'_append (m:=a) (n:=b),Nat.one_mul,List.all_append]

theorem links_sound (g : Geometry) (h : linkRange g 0 g.size=true) : Linked g :=
  linked_of_test (fun i hi => List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨by omega,by omega⟩))

end CoveringSystems.HeightAtoms
