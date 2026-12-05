import CrossingLemma.DiskCore

namespace CrossingLemma.Disk

/-- The selected triples contain at most one omitted external occurrence. -/
inductive Selection : Bool → Group → Group → Group → Prop where
  | none {x y z} : x ∈ groups 0 false → y ∈ groups 1 false → z ∈ groups 2 false → Selection false x y z
  | first {x y z} : x ∈ groups 0 true → y ∈ groups 1 false → z ∈ groups 2 false → Selection true x y z
  | second {x y z} : x ∈ groups 0 false → y ∈ groups 1 true → z ∈ groups 2 false → Selection true x y z
  | third {x y z} : x ∈ groups 0 false → y ∈ groups 1 false → z ∈ groups 2 true → Selection true x y z

def allArcs (x y z : Group) := x.arcs++y.arcs++z.arcs
def countedArcs (x y z : Group) := x.counted++y.counted++z.counted

def capacity (x y z : Group) := ∀ e ∈ allArcs x y z, (allArcs x y z).countP (alternates e) ≤ 4

def ports (x y z : Group) := (portList boolLogic (reader x y z)).count true

def heavyAt (x y z : Group) (i : Nat) := (countedArcs x y z).any fun e =>
  (arcPorts e).getLsbD i && 2 ≤ (allArcs x y z).countP (alternates e)

def portScore (x y z : Group) (i : Nat) : Nat :=
  if heavyAt x y z i then 2 else if twicePort boolLogic (reader x y z) i then 1 else 0

def score (x y z : Group) := ((List.range 6).map (portScore x y z)).sum

private theorem any_true (xs : List Bool) : boolLogic.any xs = true ↔ true ∈ xs := by
  induction xs with
  | nil => simp [Logic.any,boolLogic]
  | cons b bs ih =>
    change (b || boolLogic.any bs) = true ↔ _
    simp [ih]

private theorem hit_lower {x y z : Group} {e k} (h : hitsAtLeast boolLogic (reader x y z) e k = true) :
    k ≤ (allArcs x y z).countP (alternates e) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp (any_true _ |>.mp h)
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hi
  dsimp only at hj
  split at hj
  · rename_i hchoice
    simp only [Bool.and_eq_true] at hchoice
    have hij := hchoice.1
    simp [boolLogic,reader,readAtom] at hj
    simp only [allArcs,List.countP_append]
    simp only [decide_eq_true_eq] at hij
    omega
  · contradiction

private theorem overflow_impossible {x y z} (cap : capacity x y z) : overflow boolLogic (reader x y z) = false := by
  cases hh : overflow boolLogic (reader x y z) with
  | false => rfl
  | true =>
    obtain ⟨e,_,h⟩ := List.mem_map.mp ((any_true _).mp hh)
    change (_ && _) = true at h; rw [Bool.and_eq_true] at h
    obtain ⟨pr,hi⟩ := h
    have := hit_lower hi
    have mem : e ∈ allArcs x y z := by simpa [allArcs,anyCore,boolLogic,reader,readAtom,or_assoc] using pr
    have := cap e mem; omega

private theorem open_port : arcs.all (fun e => internal e || (List.range 6).any fun i => (arcPorts e).getLsbD i) = true := by decide +kernel

private theorem one_le_sum {i : Nat} {xs : List Nat} (h : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih => simp only [List.mem_cons] at h; simp only [List.sum_cons]; rcases h with rfl|u <;> grind

private theorem strong_score {x y z} (h : strong boolLogic (reader x y z) = true) : 2 ≤ score x y z := by
  obtain ⟨e,he,b⟩ := List.mem_map.mp ((any_true _).mp h)
  change (_ && _) = true at b; rw [Bool.and_eq_true] at b
  obtain ⟨pr,hi⟩ := b
  have hits := hit_lower hi
  have ext : internal e = false ∧ e ∈ countedArcs x y z := by
    simp [anyCore,boolLogic,reader,readAtom] at pr
    simp only [countedArcs,List.mem_append]; grind
  have port := List.all_eq_true.mp open_port e he
  rw [ext.1,Bool.false_or] at port
  obtain ⟨i,mem,here⟩ := List.any_eq_true.mp port
  have heavy : heavyAt x y z i = true := List.any_eq_true.mpr ⟨e,ext.2,by simp [here,hits]⟩
  apply one_le_sum
  apply List.mem_map.mpr; exact ⟨i,mem,by simp [portScore,heavy]⟩

private theorem multi_le_score (x y z : Group) (ls : List Nat) :
    (ls.map (twicePort boolLogic (reader x y z))).count true ≤ (ls.map (portScore x y z)).sum := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons a ls ih =>
    cases h : twicePort boolLogic (reader x y z) a <;> cases g : heavyAt x y z a <;>
      simp [portScore,h,g] <;> omega

/-- One omitted external edge (shared), or none. The initial core crossing
is excluded from the per-arc counts in capacity and heavyAt. -/
theorem signature_of_good {sh x y z} (all : good boolLogic sh (reader x y z) = true) (cap : capacity x y z) :
    (if sh then 1 else 2) ≤ ports x y z ∧
      (ports x y z ≤ (if sh then 2 else 3) → 2 ≤ score x y z) := by
  unfold good at all
  change (overflow boolLogic (reader x y z) || (_ && (_ || _))) = true at all
  rw [overflow_impossible cap,Bool.false_or,Bool.and_eq_true] at all
  obtain ⟨lb,upper⟩ := all
  rw [logic_enough] at lb
  refine ⟨of_decide_eq_true lb,?_⟩
  intro small
  rw [Bool.or_eq_true] at upper
  rcases upper with many|bon
  · rw [logic_enough] at many; have enough := of_decide_eq_true many
    unfold ports at small; cases sh <;> simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> omega
  · change (_ || _) = true at bon; rw [Bool.or_eq_true] at bon
    rcases bon with h|m
    · exact strong_score h
    · rw [logic_enough] at m; exact Nat.le_trans (of_decide_eq_true m) (multi_le_score x y z _)

end CrossingLemma.Disk
