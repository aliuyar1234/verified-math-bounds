import AcyclicIndex.Writes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace AcyclicIndex.LastWrite

def graph : Graph := ⟨15, [(0, 1), (1, 2), (2, 8), (8, 9), (10, 11), (11, 12), (0, 12), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (0, 7), (8, 11), (9, 13), (10, 14), (9, 10)]⟩
def D := graph.ids [0,1,2,3,4,5,6,7]
def T := graph.ids [0,1,2,8,9,10,11,12]
def probe := graph.idOf (9,10)
def blank : State := List.replicate 17 0
def initialLabels := [0,1,0,1,1,0,1,2,3,2,3,2,3,4,2,3]
def J := (List.range 16).zip initialLabels
def beforeProbe : State := applyWrites J blank

private def allCycles : List (List Nat) := [[0, 1, 2, 3, 16, 4, 5, 6], [0, 1, 2, 13, 5, 6], [0, 1, 7, 8, 9, 10, 11, 12], [12, 11, 10, 9, 8, 7, 2, 3, 16, 4, 5, 6], [12, 11, 10, 9, 8, 7, 2, 13, 5, 6], [3, 16, 4, 13]]
private def table : List Constraints := [⟨[1, 6, 12],[]⟩,
  ⟨[0, 2, 7],[]⟩,
  ⟨[1, 3, 7, 13],[]⟩,
  ⟨[2, 13, 14, 16],[(16, 4, 13)]⟩,
  ⟨[5, 13, 15, 16],[(13, 3, 16)]⟩,
  ⟨[4, 6, 13],[]⟩,
  ⟨[0, 5, 12],[]⟩,
  ⟨[1, 2, 8],[]⟩,
  ⟨[7, 9],[]⟩,
  ⟨[8, 10],[]⟩,
  ⟨[9, 11],[]⟩,
  ⟨[10, 12],[]⟩,
  ⟨[0, 6, 11],[]⟩,
  ⟨[2, 3, 4, 5],[(3, 16, 4)]⟩,
  ⟨[3, 16],[]⟩,
  ⟨[4, 16],[]⟩,
  ⟨[3, 4, 14, 15],[(4, 13, 3)]⟩]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cycles_eq : graph.cycles = allCycles := by decide +kernel
private theorem table_eq : graph.table = table := by
  decide +kernel

theorem geometry : graph.valid = true ∧ graph.edges.length = 17 ∧ graph.maxDegree = 3 := by decide

theorem octagons : (graph.cycles.filter fun c => c.length == 8 && c.contains 0 && c.contains 1) = [T,D] := by
  rw [cycles_eq]
  decide

theorem phaseTwoOctagon : (graph.cycles.filter fun c => c.length == 8 && c.contains 8 && c.contains 9) = [D] := by
  rw [cycles_eq]
  decide

theorem prefix_positive : 0 < pathWeight graph.table 10 6 J blank ∧
    0 < pathWeight graph.table 10 10 J blank := by
  rw [table_eq]
  decide +kernel

theorem prefix_safe : (List.range 17).all (fun n => fourSafe graph (applyWrites (J.take n) blank)) = true := by
  simp only [fourSafe, cycles_eq]
  decide +kernel

theorem legal_probe : choices graph.table 10 beforeProbe probe = [0,5,6,7,8,9] := by
  rw [table_eq]
  decide

def post (c : Nat) := beforeProbe.set probe (c+1)

theorem dispatch : [0,5,6,7,8,9].all (fun c =>
    !bichrom (post c) D && (bichrom (post c) T == (c == 0))) = true := by decide

/-- Global edge order, omitting the two earliest opposite-parity edges for FLM. -/
def schedule (flm : Bool) (cycle : List Nat) : List Nat :=
  (List.range 17).filter fun e => cycle.contains e && (!flm || (e != 0 && e != 1))

def phase (flm : Bool) (c : Nat) : Tree State :=
  let s := post c
  writes graph.table 10 10 (schedule flm (if bichrom s T then T else D)) s

def hit (s : State) : ℚ := if hue s probe == 6 then 1 else 0

/-- Conditional kernel after the sixteen specified assignments. -/
def conditional (flm : Bool) : ℚ :=
  (Tree.uniform ((choices graph.table 10 beforeProbe probe).take (if flm then 6 else 10))
    (.leaf beforeProbe) (phase flm)).mean hit

def keepThenFive (flm : Bool) := (schedule flm T).map (fun e =>
  (e, if e == probe then 5 else hue (post 0) e - 1))

private theorem hit_pos (s : State) : 0 ≤ hit s := by unfold hit; split <;> decide

private theorem zero_branch (flm : Bool) :
    pathWeight graph.table 10 10 (keepThenFive flm) (post 0) ≤ (phase flm 0).mean hit := by
  have hh : hit (applyWrites (keepThenFive flm) (post 0)) = 1 := by cases flm <;> decide
  have h := path_lower graph.table 10 10 (keepThenFive flm) (post 0) hit hit_pos hh
  have ha : bichrom (post 0) T = true := by decide
  simpa [keepThenFive, phase, ha, List.map_map, Function.comp_def] using h

private theorem five_branch (flm : Bool) : (phase flm 5).mean hit = 1 := by
  have ha : bichrom (post 5) T = false := by decide
  simp only [phase, ha, Bool.false_eq_true, ite_false]
  apply Eq.trans (writes_preserve _ _ _ probe _ _ (fun h => if h == 6 then 1 else 0) _)
  · decide
  · cases flm <;> decide

private theorem branches (flm : Bool) :
    conditional flm = ((phase flm 0).mean hit + (phase flm 5).mean hit +
      (phase flm 6).mean hit + (phase flm 7).mean hit +
      (phase flm 8).mean hit + (phase flm 9).mean hit) / 6 := by
  unfold conditional
  rw [legal_probe]
  cases flm <;> simp [Tree.uniform, Tree.mean, Fin.sum_univ_succ, add_assoc] <;> norm_num

private theorem lower (flm : Bool) :
    (1 + pathWeight graph.table 10 10 (keepThenFive flm) (post 0)) / 6 ≤ conditional flm := by
  rw [branches, five_branch]
  have h0 := zero_branch flm
  have hn := fun i => Tree.mean_nonneg (phase flm i) hit_pos
  linarith [hn 6, hn 7, hn 8, hn 9]

theorem gkpt_counterexample : (1/6 : ℚ) < 8429569/50577408 ∧
    8429569/50577408 ≤ conditional false := by
  refine ⟨by norm_num, ?_⟩
  apply le_trans _ (lower false)
  rw [table_eq]
  decide +kernel

theorem flm_counterexample : (1/6 : ℚ) < 131713/790272 ∧
    131713/790272 ≤ conditional true := by
  refine ⟨by norm_num, ?_⟩
  apply le_trans _ (lower true)
  rw [table_eq]
  decide +kernel

end AcyclicIndex.LastWrite
