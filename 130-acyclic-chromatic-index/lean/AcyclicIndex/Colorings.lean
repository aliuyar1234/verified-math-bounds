import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Card

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

abbrev Painting (V C : Type*) := Sym2 V → Option C

def Proper (f : Painting V C) : Prop :=
  ∀ v x y a, f s(v,x) = some a → f s(v,y) = some a → x = y

def pairGraph (f : Painting V C) (a b : C) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (f s(x,y) = some a ∨ f s(x,y) = some b)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Acyclic (f : Painting V C) : Prop := ∀ a b, (pairGraph f a b).IsAcyclic

def mask (S : Finset (Sym2 V)) (f : Painting V C) : Painting V C :=
  fun e => if e ∈ S then f e else none

def Supports (S : Finset (Sym2 V)) (f : Painting V C) : Prop :=
  ∀ e, (∃ c, f e = some c) ↔ e ∈ S

def Listed (L : Sym2 V → Finset C) (f : Painting V C) : Prop :=
  ∀ e c, f e = some c → c ∈ L e

noncomputable def colorings (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) : Finset (Painting V C) := by
  classical
  exact (Fintype.piFinset (fun e => insertNone (L e))).filter fun f =>
    Supports S f ∧ Proper f ∧ Acyclic f

omit [DecidableEq C] in
theorem mem_colorings {L : Sym2 V → Finset C} {S : Finset (Sym2 V)} {f : Painting V C} :
    f ∈ colorings L S ↔ Listed L f ∧ Supports S f ∧ Proper f ∧ Acyclic f := by
  classical
  simp only [colorings, mem_filter, Fintype.mem_piFinset, mem_insertNone]
  rfl

omit [Fintype V]  [DecidableEq C] in
theorem mask_some {T : Finset (Sym2 V)} {f : Painting V C} {e c} :
    mask T f e = some c ↔ e ∈ T ∧ f e = some c := by
  by_cases h : e ∈ T <;> simp [mask,h]

omit [DecidableEq C] in
theorem restrict_coloring {S T : Finset (Sym2 V)} {L : Sym2 V → Finset C}
    {f : Painting V C} (h : f ∈ colorings L S) (hTS : T ⊆ S) :
    mask T f ∈ colorings L T := by
  obtain ⟨hl,hs,hp,ha⟩ := mem_colorings.mp h
  apply mem_colorings.mpr
  refine ⟨fun e c he => hl e c (mask_some.mp he).2, ?_, ?_, ?_⟩
  · intro e
    simp only [mask_some, exists_and_left, and_iff_left_iff_imp]
    exact fun he => (hs e).mpr (hTS he)
  · exact fun v x y c hx hy => hp v x y c (mask_some.mp hx).2 (mask_some.mp hy).2
  · intro a b
    apply (ha a b).anti
    exact fun x y hxy => ⟨hxy.1, hxy.2.imp (fun h => (mask_some.mp h).2) (fun h => (mask_some.mp h).2)⟩

omit [DecidableEq C] in
theorem empty_coloring (L : Sym2 V → Finset C) : (fun _ => none) ∈ colorings L ∅ := by
  apply mem_colorings.mpr
  refine ⟨by simp [Listed], by simp [Supports], by simp [Proper], ?_⟩
  intro a b
  have eq : pairGraph (fun _ : Sym2 V => none) a b = ⊥ := by ext; simp [pairGraph]
  rw [eq]
  exact SimpleGraph.isAcyclic_bot

end AcyclicIndex.Codegree
