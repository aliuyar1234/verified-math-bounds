import AcyclicIndex.LastWrite

namespace AcyclicIndex.Tree

/-- Follow the recorded zero-based branch indices and multiply their draw
probabilities. The untouched subtree contains every possible continuation. -/
def cut : Tree α → List Nat → Option (Tree α × ℚ)
  | t, [] => some (t,1)
  | .leaf _, _::_ => none
  | .draw n child, i::is =>
    if h : i < n+1 then
      (cut (child ⟨i,h⟩) is).map fun (t,w) => (t,w/((n:ℚ)+1))
    else none

def cylinder (t : Tree α) (is : List Nat) (r : α → ℚ) : ℚ :=
  ((t.cut is).map fun (u,w) => w*u.mean r).getD 0

end AcyclicIndex.Tree

namespace AcyclicIndex.LastWrite

def afterPrefix (flm : Bool) (s : State) : Tree State :=
  Tree.uniform ((choices graph.table 10 s probe).take (if flm then 6 else 10)) (.leaf s) fun c =>
    let t := s.set probe (c+1)
    writes graph.table 10 10 (schedule flm (if bichrom t T then T else D)) t

def validatorToPhaseTwo (flm : Bool) : Tree State :=
  (writes graph.table 10 (if flm then 6 else 10) (List.range 16) blank).bind (afterPrefix flm)

def prefixIndices := [0,0,0,0,1,0,0,0,2,2,2,2,0,2,1,2]

def prefixMass (flm : Bool) : ℚ :=
  if flm then 1/2821109907456 else 1/1405871470483200

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cut_J (flm : Bool) : (validatorToPhaseTwo flm).cut prefixIndices =
    some (afterPrefix flm beforeProbe,prefixMass flm) := by
  cases flm <;> rfl'

theorem prefix_conditioning (flm : Bool) :
    0 < (validatorToPhaseTwo flm).cylinder prefixIndices (fun _ => 1) ∧
    (validatorToPhaseTwo flm).cylinder prefixIndices hit /
      (validatorToPhaseTwo flm).cylinder prefixIndices (fun _ => 1) = conditional flm := by
  simp only [Tree.cylinder, cut_J, Option.map_some, Option.getD_some, Tree.mean_const, mul_one]
  have hp : 0 < prefixMass flm := by cases flm <;> norm_num [prefixMass]
  refine ⟨hp,?_⟩
  change prefixMass flm * conditional flm / prefixMass flm = _
  field_simp

theorem prefix_anterior : ∀ i ∈ List.range 16, i < probe ∧
    graph.edges[i]! ≠ graph.edges[probe]! := by decide

end AcyclicIndex.LastWrite

namespace AcyclicIndex.LastWrite

def ranks (cap : Nat) : State → List (Nat × Nat) → Option (List Nat)
  | _, [] => some []
  | s, (e,c)::rest => do
    let opts := (choices graph.table 10 s e).take cap
    if c ∈ opts then
      return opts.idxOf c :: (← ranks cap (s.set e (c+1)) rest)
    else none

set_option maxHeartbeats 0 in
theorem prefix_ranks : ranks 6 blank J = some prefixIndices ∧ ranks 10 blank J = some prefixIndices := by decide +kernel

/-- All sixteen literals have their phase-one write time. The observed edge
is initialized last and can only acquire a later write time in phase one. -/
def lastTimeAtPhaseTwo (flm : Bool) (c : Nat) (e : Nat) : Nat :=
  let es := schedule flm (if bichrom (post c) T then T else D)
  if e ∈ es then 17 + es.idxOf e else e

theorem strict_anterior : ∀ flm : Bool, [0,5,6,7,8,9].all (fun c =>
    (List.range 16).all (fun i => i < lastTimeAtPhaseTwo flm c probe)) = true := by decide +kernel

theorem gkpt_conditioned_last_write :
    (1/6 : ℚ) < 8429569/50577408 ∧ 8429569/50577408 ≤
    (validatorToPhaseTwo false).cylinder prefixIndices hit /
      (validatorToPhaseTwo false).cylinder prefixIndices (fun _ => 1) := by
  rw [(prefix_conditioning false).2]
  exact gkpt_counterexample

theorem flm_conditioned_last_write :
    (1/6 : ℚ) < 131713/790272 ∧ 131713/790272 ≤
    (validatorToPhaseTwo true).cylinder prefixIndices hit /
      (validatorToPhaseTwo true).cylinder prefixIndices (fun _ => 1) := by
  rw [(prefix_conditioning true).2]
  exact flm_counterexample

end AcyclicIndex.LastWrite
