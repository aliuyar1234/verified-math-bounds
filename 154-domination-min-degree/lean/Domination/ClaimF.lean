import Domination.Graph

namespace Domination.ClaimF

/-- White vertices 0 and 1 form an edge, 2 is isolated. The remaining 30
    white vertices form 15 disjoint edges beginning at vertex 3. -/
private def whiteEdge (i j : Nat) : Bool :=
  (i == 0 && j == 1) || (3 ≤ i && (i-3)%2 == 0 && j == i+1)

private def shared : List (List Nat) :=
  [[0,2],[1,2]] ++ (List.range 3).map (fun i => [2,3+2*i]) ++
    (List.range 6).map (fun i => [i/3,9+4*i,11+4*i])

/-- Private leaves at each of the 30 additional white vertices fill its
    degree deficit. The two endpoints and the isolate already have degree five. -/
private def blueSupports : List (List Nat) :=
  shared ++ (List.range 30).flatMap fun i =>
    let v := i+3
    List.replicate (4 - (shared.filter (fun s => v ∈ s)).length) [v]

private def forward (i j : Nat) : Bool :=
  if j < 33 then whiteEdge i j
  else if j < 149 then i < 33 && (blueSupports[j-33]?.getD []).contains i
  else decide (33 ≤ i)

/-- 33 white vertices, 116 blues, and a red clique of order six. -/
def graph : SimpleGraph 155 where
  adj u v := if u < v then forward u.val v.val else if v < u then forward v.val u.val else false
  symm u v := by
    by_cases h : u < v
    · simp [h, show ¬v < u from by omega]
    · by_cases h' : v < u <;> simp [h, h']
  loopless u := by simp

def selected : List (Fin 155) := [149,150,151,152,153,154]
def pair : List (Fin 155) := [33,34]

def old : Params :=
  ⟨5,105,35,fun | 0 => 0 | 1 => 14 | 2 => 17 | 3 => 19 | 4 => 21 | _ => 23⟩

private def whiteIds : List (Fin 155) :=
  (List.finRange 33).map fun i => ⟨i.val, by omega⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

theorem min_degree : ∀ v : Fin 155, 5 ≤ degree graph v := by decide +kernel

theorem concrete_residual :
    white graph selected = whiteIds ∧ white graph (pair ++ selected) = whiteIds.drop 3 := by
  decide +kernel

theorem shared_isolate_counterexample :
    pair.Nodup ∧ (pair ++ selected).Nodup ∧
    potential old graph selected = potential old graph (pair ++ selected) + 160 ∧
    160 < old.T * pair.length := by
  obtain ⟨hb, ha⟩ := concrete_residual
  unfold potential
  rw [hb, ha]
  decide +kernel

/-- The full graph, the original potential, the proposed move and its
    shortfall are checked together. -/
theorem counterexample :
    (∀ v : Fin 155, 5 ≤ degree graph v) ∧ (pair ++ selected).Nodup ∧ pair.length = 2 ∧
    potential old graph selected = 2824 ∧ potential old graph (pair ++ selected) = 2664 ∧
    potential old graph selected - potential old graph (pair ++ selected) = 160 ∧
    160 < old.T * pair.length := by
  obtain ⟨_,nd,hdrop,short⟩ := shared_isolate_counterexample
  have initial : potential old graph selected = 2824 := by
    unfold potential
    rw [concrete_residual.1]
    decide +kernel
  exact ⟨min_degree,nd,rfl,initial,by omega,by omega,short⟩

end Domination.ClaimF
