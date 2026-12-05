import AcyclicIndex.FiniteGraph

namespace AcyclicIndex.KLS

abbrev Cycle := List Nat
abbrev Mark := Nat × Cycle

def rotated (m : Mark) : Cycle := m.2.rotateLeft (m.2.idxOf m.1)
def scope (m : Mark) := (rotated m).take (m.2.length-2)
def triple (m : Mark) : Nat × Nat × Nat := (m.1,(rotated m)[1]!,m.2.length/2)

structure Machine where
  graph : Graph
  palette : Nat
  priority : List Nat
  oriented : List Cycle

def canonicalCycle (c : Cycle) : Cycle :=
  let e := c.min?.getD 0
  min (rotated (e,c)) (rotated (e,c.reverse))

def Machine.wellFormed (m : Machine) : Bool :=
  m.graph.valid && m.priority.Nodup && m.priority.length == m.graph.edges.length &&
    m.priority.all (· < m.graph.edges.length) &&
    m.oriented.length == m.graph.cycles.length &&
    m.graph.cycles.all (fun c => m.oriented.any (fun o => canonicalCycle o == canonicalCycle c))

def Machine.bad (m : Machine) (s : State) := m.oriented.filter (bichrom s)

def select (priority allowed : List Nat) (bad : List Cycle) : Option Mark :=
  priority.findSome? fun e =>
    if allowed.contains e then (bad.find? fun c => c.contains e).map (fun c => (e,c))
    else none

/-- Assign the colors specified by the target, checking availability after
each individual assignment. The returned state records every write. -/
def paint (table : List Constraints) (q : Nat) (target : State) :
    List Nat → State → Option State
  | [], s => some s
  | e::es, s =>
    let h := hue target e
    if 0 < h && h ≤ q && (table[e]?.getD ⟨[],[]⟩).permits s (h-1) then
      paint table q target es (s.set e h)
    else none

def Machine.recolor (m : Machine) (s : State) (mark : Mark) (target : State) :=
  paint m.graph.table m.palette target (m.priority.filter fun e => (scope mark).contains e) s

inductive Forest
  | nil
  | cons (mark : Mark) (afterWrites : State) (children siblings : Forest)
  deriving Repr

namespace Forest

def inputs : Forest → List (Nat × Nat × Nat)
  | .nil => []
  | .cons m _ ch rest => triple m :: (ch.inputs ++ rest.inputs)

/-- Canonical parentheses encoding. Sorting the padded child strings erases
sibling order; unmarked leaves have encoding (). -/
def shapes : Forest → List String
  | .nil => []
  | .cons m _ ch rest =>
    let kids := ch.shapes
    let leaves := List.replicate (m.2.length-2-kids.length) "()"
    ("(" ++ String.join ((kids ++ leaves).mergeSort) ++ ")") :: rest.shapes

/-- A big-step execution of the actual recursive loops. After each child
returns the parent rechecks all eligible edges, including previously scanned ones. -/
inductive Runs (m : Machine) : List Nat → State → Forest → State → Prop
  | stop {allowed s} (h : select m.priority allowed (m.bad s) = none) :
      Runs m allowed s .nil s
  | call {allowed s mark t after last ch rest}
      (selected : select m.priority allowed (m.bad s) = some mark)
      (writes : m.recolor s mark t = some t)
      (child : Runs m (scope mark) t ch after)
      (siblings : Runs m allowed after rest last) :
      Runs m allowed s (.cons mark t ch rest) last

/-- The validator selects a bichromatic cycle from the triple alone. -/
def validateStep (m : Machine) (s : State) (input : Nat × Nat × Nat) (t : State) : Option State := do
  let [c] := (m.bad s).filter (fun c => c.contains input.1 && triple (input.1,c) == input) | none
  m.recolor s (input.1,c) t

def validate (m : Machine) : State → List ((Nat × Nat × Nat) × State) → Option State
  | s, [] => some s
  | s, (input,t)::rest => do
    let next ← validateStep m s input t
    validate m next rest

def record : Forest → List ((Nat × Nat × Nat) × State)
  | .nil => []
  | .cons m t ch rest => (triple m,t)::(ch.record ++ rest.record)

end Forest
end AcyclicIndex.KLS
