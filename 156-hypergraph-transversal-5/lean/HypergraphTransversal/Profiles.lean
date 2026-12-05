import Std

namespace HypergraphTransversal.Profiles

/-- Each column records its trace size and its multiplicity. -/
abbrev Profile := List (Nat × Nat)

def incidences (p : Profile) := (p.map fun (j,z) => j*z).sum
def slots (k : Nat) (p : Profile) := (p.map fun (j,z) => (j*(k-j))*z).sum

def Feasible (k L I A : Nat) (sizes : List Nat) (p : Profile) : Prop :=
  p.map Prod.fst = sizes ∧ incidences p = I ∧ slots k p ≤ A ∧
  ∀ j z, (j,z) ∈ p → z > 0 → k-j ≤ L

private def limit (k L I A j : Nat) :=
  if L < k-j then 0 else
    if j*(k-j) = 0 then I/j else min (I/j) (A/(j*(k-j)))

def enumerate (k L : Nat) : List Nat → Nat → Nat → List Profile
  | [], I, _ => if I = 0 then [[]] else []
  | j :: js, I, A =>
    (List.range (limit k L I A j + 1)).flatMap fun z =>
      (enumerate k L js (I-j*z) (A-j*(k-j)*z)).map ((j,z) :: ·)

private theorem le_limit {k L I A j z : Nat} (hj : 0 < j) :
    z ≤ limit k L I A j ↔ j*z ≤ I ∧ j*(k-j)*z ≤ A ∧ (0 < z → k-j ≤ L) := by
  unfold limit
  by_cases h : L < k-j
  · simp [h]
    constructor
    · rintro rfl
      simp
    · intro hr
      by_cases hz : 0 < z
      · have := hr.2.2 hz
        omega
      · omega
  · have hh : k-j ≤ L := by omega
    by_cases hz : j*(k-j) = 0
    · simp [h,hz,hh,Nat.le_div_iff_mul_le hj, Nat.mul_comm]
    · have hp : 0 < j*(k-j) := Nat.zero_lt_of_ne_zero hz
      simp [h,hz,hh,Nat.le_min,Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hp,
        Nat.mul_comm]

theorem enumerate_iff (k L : Nat) (sizes : List Nat) (hpos : ∀ j ∈ sizes, 0 < j)
    (I A : Nat) (p : Profile) : p ∈ enumerate k L sizes I A ↔ Feasible k L I A sizes p := by
  induction sizes generalizing I A p with
  | nil =>
    cases p <;> by_cases he : I = 0 <;> simp_all [enumerate, Feasible, incidences, slots] <;> omega
  | cons j js ih =>
    have hj := hpos j (by simp)
    have hjs : ∀ i ∈ js, 0 < i := fun i hi => hpos i (by simp [hi])
    simp only [enumerate, List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff]
    constructor
    · rintro ⟨z,hz,q,hq,rfl⟩
      obtain ⟨hi,ha,hl⟩ := (le_limit hj).mp hz
      obtain ⟨hs,hi',ha',hl'⟩ := (ih hjs _ _ _).mp hq
      refine ⟨by simp [hs], ?_, ?_, ?_⟩
      · change j*z + incidences q = I
        omega
      · change j*(k-j)*z + slots k q ≤ A
        omega
      · intro a b hab hb
        rcases List.mem_cons.mp hab with h | h
        · cases h
          exact hl hb
        · exact hl' _ _ h hb
    · rintro ⟨hs,hi,ha,hl⟩
      cases p with
      | nil => simp at hs
      | cons x q =>
        obtain ⟨j',z⟩ := x
        simp only [List.map_cons, List.cons.injEq] at hs
        obtain ⟨rfl,hs⟩ := hs
        change j'*z + incidences q = I at hi
        change j'*(k-j')*z + slots k q ≤ A at ha
        refine ⟨z,(le_limit hj).mpr ⟨by omega,by omega,hl _ _ (by simp)⟩,q,?_,rfl⟩
        apply (ih hjs _ _ _).mpr
        exact ⟨hs,by omega,by omega,fun a b hab => hl _ _ (by simp [hab])⟩

def expand (p : Profile) := p.flatMap fun (j,z) => List.replicate z j

/-- A nonempty residual on no available vertices gets a prohibitive bound.
    The finite checks never need that branch for a successful alternative. -/
def greedy (sizes : List Nat) : Nat → Nat → Nat
  | 0, b => if b = 0 then 0 else b + sizes.sum + 1
  | u+1, b =>
    if b = 0 then 0 else
    let need := ((sizes.take b).map (fun s => min s (u+1))).sum
    1 + greedy sizes u (b - (need + u)/(u+1))

def repeatBound (k D t : Nat) (p : Profile) :=
  let L := D*(k-1)+1-t
  let B := L/2
  min (t*L-slots k p) (t*B-(p.map (fun (j,z) => (j*z)*((k-j)+B-L))).sum)

def coverCost (k D t : Nat) (p : Profile) :=
  let A := expand p
  let B := (D*(k-1)+1-t)/2
  let R := repeatBound k D t p
  p.foldl (fun best (j,z) =>
    if z = 0 then best else
    let pairs := min (j*B/2) ((B+1)*R/(2*z))
    let hits := max 1 (j*(D-1)+1-pairs)
    let rest := (A.erase j).take (A.length-hits)
    min best (j + greedy rest (t-j) rest.length)) (greedy A t A.length)

structure Row where
  k : Nat
  D : Nat
  t : Nat
  denom : Nat
  weight : Nat
  step : Nat

def Row.profiles (r : Row) :=
  let L := r.D*(r.k-1)+1-r.t
  enumerate r.k L (List.range' 1 r.k) (r.D*r.t) (r.t*L)

theorem Row.exhaustive (r : Row) (p : Profile) :
    p ∈ r.profiles ↔ Feasible r.k (r.D*(r.k-1)+1-r.t) (r.D*r.t)
      (r.t*(r.D*(r.k-1)+1-r.t)) (List.range' 1 r.k) p := by
  apply enumerate_iff
  intro j hj
  simp [List.mem_range'] at hj
  omega

def Row.payment (r : Row) (p : Profile) :=
  r.t*r.weight + (r.k*(expand p).length-r.D*r.t)*r.step

def Row.surplus (r : Row) (p : Profile) : Int :=
  (r.payment p : Int) - (r.denom * coverCost r.k r.D r.t p : Nat)

def Row.certificate (r : Row) (count gap : Nat) : Prop :=
  r.profiles.length = count ∧
  (r.profiles.map r.surplus).min? = some (gap : Int)

end HypergraphTransversal.Profiles

