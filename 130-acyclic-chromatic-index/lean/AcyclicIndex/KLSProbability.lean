import AcyclicIndex.Petals
import AcyclicIndex.Sibling
import AcyclicIndex.Writes

namespace AcyclicIndex.KLS

def labelsFor (target : State) (es : List Nat) := es.map (fun e => (e,hue target e-1))

theorem paint_positive (table : List Constraints) (q : Nat) (target : State) (es : List Nat)
    (s t : State) (h : paint table q target es s = some t) :
    0 < pathWeight table q q (labelsFor target es) s ∧ applyWrites (labelsFor target es) s = t := by
  induction es generalizing s with
  | nil =>
    have he : s = t := Option.some.inj h
    exact ⟨show (0:ℚ)<1 by decide,he⟩
  | cons e es ih =>
    simp only [paint] at h
    split_ifs at h with hc
    · obtain ⟨⟨hp,hq⟩,hpermit⟩ := Bool.and_eq_true_iff.mp hc |>.elim
        (fun h₁ h₂ => And.intro (Bool.and_eq_true_iff.mp h₁) h₂)
      have hh : 0 < hue target e := of_decide_eq_true hp
      have hhq : hue target e ≤ q := of_decide_eq_true hq
      have hs : hue target e-1+1 = hue target e := by omega
      have hlen : (choices table q s e).length ≤ q := by
        simpa [choices] using (List.length_filter_le (fun c => (table[e]?.getD ⟨[],[]⟩).permits s c) (List.range q))
      have hcand : hue target e-1 ∈ (choices table q s e).take q := by
        rw [List.take_of_length_le hlen]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),hpermit⟩
      obtain ⟨hw,heq⟩ := ih _ h
      constructor
      · simp only [labelsFor, List.map_cons, pathWeight, ite_eq_left hcand, hs]
        exact div_pos hw (by exact_mod_cast List.length_pos_of_mem hcand)
      · simpa [labelsFor,applyWrites,hs] using heq

/-- Probability of the prescribed writes in the call forest. Leaf labels
can also serve as rewards. The return state of each child starts the next sibling. -/
def Forest.executionWeight (m : Machine) : Forest → State → (State → ℚ) → ℚ
  | .nil, s, r => r s
  | .cons mark t ch rest, s, r =>
    let es := m.priority.filter (fun e => (scope mark).contains e)
    pathWeight m.graph.table m.palette m.palette (labelsFor t es) s *
      ch.executionWeight m t (fun after => rest.executionWeight m after r)

theorem Forest.Runs.positive {m : Machine} {allowed : List Nat} {s t : State} {tree : Forest}
    (h : Forest.Runs m allowed s tree t) (r : State → ℚ) (hr : 0 < r t) :
    0 < tree.executionWeight m s r := by
  induction h generalizing r with
  | stop => exact hr
  | call _ writes _ _ ihch ihrest =>
    exact mul_pos (paint_positive _ _ _ _ _ _ writes).1 (ihch _ (ihrest _ hr))

theorem Petals.positive_family (r : Nat) :
    ∃ f : (Fin r → Fin 5) → Forest, Function.Injective f ∧
      Function.Injective (fun w => (f w).inputs) ∧
      (∀ w v, (f w).shapes = (f v).shapes) ∧
      ∀ w, (f w).inputs.length = 2*r+1 ∧ 0 < (f w).executionWeight Petals.machine Petals.initial (fun _ => 1) ∧
        ∃ final, Forest.Runs Petals.machine Petals.machine.priority Petals.initial (f w) final ∧
          Forest.validate Petals.machine Petals.initial (f w).record = some final := by
  obtain ⟨f,hi,ht,hs,h⟩ := Petals.five_choices r
  refine ⟨f,hi,ht,hs,?_⟩
  intro w
  obtain ⟨hl,t,hr,hv⟩ := h w
  exact ⟨hl,hr.positive _ (by decide),t,hr,hv⟩

theorem Sibling.positive_execution : 0 < Sibling.execution.executionWeight Sibling.machine Sibling.initial (fun _ => 1) :=
  Sibling.terminating_execution.positive _ (by decide)

theorem Petals.positive_initialization :
    0 < pathWeight Petals.graph.table 8 8 (labelsFor Petals.initial Petals.machine.priority) (List.replicate 42 0) :=
  (paint_positive _ _ _ _ _ _ Petals.initialization).1

theorem Sibling.positive_initialization :
    0 < pathWeight Sibling.graph.table 16 16 (labelsFor Sibling.initial Sibling.machine.priority) (List.replicate 15 0) :=
  (paint_positive _ _ _ _ _ _ Sibling.initialization).1

end AcyclicIndex.KLS
