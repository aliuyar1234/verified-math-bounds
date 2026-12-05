import CrossingLemma.DiskModel
namespace CrossingLemma.Disk

def uses (i : Nat) (e : Arc) := (arcPorts e).getLsbD i

private theorem incrementBits (old twice hit : Bool) (k : Nat) :
    (old || hit || decide (1 ≤ k)) = (old || decide (1 ≤ k+(if hit then 1 else 0))) ∧
    (twice || (old && hit) || ((old || hit) && decide (1 ≤ k)) || decide (2 ≤ k)) =
    (twice || (old && decide (1 ≤ k+(if hit then 1 else 0))) || decide (2 ≤ k+(if hit then 1 else 0))) := by
  cases old <;> cases twice <;> cases hit <;> cases k <;> simp <;> grind

theorem fold_ports (l : List Arc) (state : Ports × Ports) (i : Nat) :
    let n := l.countP (uses i)
    let out := l.foldl addPort state
    out.1.getLsbD i = (state.1.getLsbD i || 1 ≤ n) ∧
    out.2.getLsbD i = (state.2.getLsbD i || (state.1.getLsbD i && 1 ≤ n) || 2 ≤ n) := by
  induction l generalizing state with
  | nil => simp
  | cons e l ih =>
    have H := ih (addPort state e)
    simp only [List.foldl_cons,List.countP_cons]
    dsimp only at H ⊢
    obtain ⟨one,two⟩ := H
    rw [one,two]
    simp only [addPort,BitVec.getLsbD_or,BitVec.getLsbD_and,uses]
    exact incrementBits _ _ _ _

theorem mkGroup_ports (t : Triple) (skipIdx : Option Nat) (i : Nat) :
    let g := mkGroup t skipIdx
    g.used.getLsbD i = decide (1 ≤ g.counted.countP (uses i)) ∧
    g.twice.getLsbD i = decide (2 ≤ g.counted.countP (uses i)) := by
  let g := mkGroup t skipIdx
  have H := fold_ports g.counted (0,0) i
  have zero : (0 : Ports).getLsbD i = false := by change (0 : Nat).testBit i = false; simp
  simp only [zero,Bool.false_or,Bool.false_and] at H
  dsimp only [g,mkGroup] at H ⊢
  exact H

theorem group_ports {k sh g} (h : g ∈ groups k sh) (i : Nat) :
    g.used.getLsbD i = decide (1 ≤ g.counted.countP (uses i)) ∧
      g.twice.getLsbD i = decide (2 ≤ g.counted.countP (uses i)) := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  cases sh
  · simp only [Bool.false_eq_true,ite_false,List.mem_singleton] at ht
    subst g; exact mkGroup_ports t none i
  · simp only [ite_true,List.mem_eraseDups,List.mem_map] at ht
    obtain ⟨j,_,rfl⟩ := ht; exact mkGroup_ports t _ i

theorem port_occurrences {sh x y z} (sel : Selection sh x y z) (i : Nat) :
    anyCore boolLogic (reader x y z) (.port i) = decide (1 ≤ (countedArcs x y z).countP (uses i)) ∧
    twicePort boolLogic (reader x y z) i = decide (2 ≤ (countedArcs x y z).countP (uses i)) := by
  have raw {p q r : Bool} (hx : x ∈ groups 0 p) (hy : y ∈ groups 1 q) (hz : z ∈ groups 2 r) := by
    exact And.intro (group_ports hx i) (And.intro (group_ports hy i) (group_ports hz i))
  have eqs := match sel with
    | .none a b c | .first a b c | .second a b c | .third a b c => raw a b c
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := eqs
  unfold twicePort anyCore
  simp [reader,boolLogic,readAtom,Logic.atLeast,countedArcs,List.countP_append,a,b,c,d,e,f]
  grind
end CrossingLemma.Disk
