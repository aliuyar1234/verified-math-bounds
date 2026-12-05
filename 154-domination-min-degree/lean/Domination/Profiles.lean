import Domination.Certificates

namespace Domination.Profiles

abbrev Pair := Nat × Nat
abbrev Profile := List Pair

def limit (d : Nat) := (d+1)/2
def key (d : Nat) (q : Pair) := limit d*q.1 + q.2
def valid (d : Nat) (q : Pair) : Prop :=
  q.1 < limit d ∧ q.2 < limit d ∧ 0 < q.1+q.2 ∧ q.1+q.2 ≤ d

instance (d : Nat) (q : Pair) : Decidable (valid d q) := by unfold valid; infer_instance

def total (l : Profile) (f : Pair → Nat) := (l.map f).sum
def choices (l : Profile) (f : Pair → Nat) := (l.map f).prod
def size (l : Profile) := total l Prod.fst + total l Prod.snd
def Admissible (d : Nat) (l : Profile) : Prop :=
  (∀ q ∈ l, valid d q) ∧ total l Prod.fst ≤ d-1 ∧ total l Prod.snd ≤ d-1

def pairs (d : Nat) : List Pair :=
  ((List.range (limit d)).flatMap fun a => (List.range (limit d)).map (a, ·)).filter
    fun q => decide (valid d q)

instance (d : Nat) (l : Profile) : Decidable (Admissible d l) := by unfold Admissible; infer_instance

private theorem mem_pairs {d : Nat} {q : Pair} (h : valid d q) : q ∈ pairs d := by
  obtain ⟨a,b⟩ := q
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h.1,
    List.mem_map.mpr ⟨b,List.mem_range.mpr h.2.1,rfl⟩⟩, decide_eq_true h⟩

/-- Prefix extension in nondecreasing order with entries allowed to repeat. -/
def enumerate (d : Nat) : Nat → Nat → Nat → Nat → List Profile
  | 0, _, _, _ => [[]]
  | fuel+1, lower, left, right =>
    [] :: (pairs d).flatMap fun q =>
      if lower ≤ key d q ∧ q.1 ≤ left ∧ q.2 ≤ right then
        (enumerate d fuel (key d q) (left-q.1) (right-q.2)).map (q :: ·)
      else []

def allProfiles (d : Nat) := enumerate d (2*(d-1)) 0 (d-1) (d-1)

private theorem length_le_size {d : Nat} (l : Profile) (h : ∀ q ∈ l, valid d q) :
    l.length ≤ size l := by
  induction l with
  | nil => simp [size, total]
  | cons q qs ih =>
    have hp := (h q (by simp)).2.2.1
    have hi := ih (fun a ha => h a (by simp [ha]))
    simp [size, total] at hi ⊢
    omega

private theorem enumerate_complete (d fuel : Nat) (l : Profile) (lower left right : Nat)
    (hlen : l.length ≤ fuel) (hp : ∀ q ∈ l, valid d q)
    (hs : l.Pairwise (fun a b => key d a ≤ key d b))
    (hlo : ∀ q ∈ l, lower ≤ key d q)
    (hl : total l Prod.fst ≤ left) (hr : total l Prod.snd ≤ right) :
    l ∈ enumerate d fuel lower left right := by
  induction fuel generalizing l lower left right with
  | zero =>
    have h : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, enumerate]
  | succ fuel ih =>
    cases l with
    | nil => simp [enumerate]
    | cons q qs =>
      have h := List.pairwise_cons.mp hs
      simp only [total, List.map_cons, List.sum_cons] at hl hr
      have ok : lower ≤ key d q ∧ q.1 ≤ left ∧ q.2 ≤ right :=
        ⟨hlo q (by simp), by omega, by omega⟩
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨q,mem_pairs (hp q (by simp)),?_⟩
      rw [ite_eq_left ok, List.mem_map]
      exact ⟨qs, ih qs (key d q) _ _ (by simpa using hlen)
        (fun a ha => hp a (by simp [ha])) h.2 h.1
        (by unfold total; omega) (by unfold total; omega), rfl⟩

private theorem perm_total {l s : Profile} (hp : l.Perm s) (f : Pair → Nat) :
    total l f = total s f := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; omega
  | swap => simp [total, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem perm_choices {l s : Profile} (hp : l.Perm s) (f : Pair → Nat) :
    choices l f = choices s f := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simpa [choices] using congrArg (_ * ·) ih
  | swap => simp [choices, Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem admissible_enumerated {d : Nat} {l : Profile} (h : Admissible d l) :
    ∃ s ∈ allProfiles d, s.Perm l := by
  let le (a b : Pair) := decide (key d a ≤ key d b)
  let s := l.mergeSort le
  have hp : s.Perm l := List.mergeSort_perm _ _
  have hs : s.Pairwise (fun a b => key d a ≤ key d b) := by
    simpa [le,s] using List.pairwise_mergeSort (le := le)
      (by intros; simp_all [le]; omega) (by intros; simp [le]; omega) l
  have hv : ∀ q ∈ s, valid d q := fun q hq => h.1 q (hp.mem_iff.mp hq)
  have hl : total s Prod.fst ≤ d-1 := (perm_total hp Prod.fst) ▸ h.2.1
  have hr : total s Prod.snd ≤ d-1 := (perm_total hp Prod.snd) ▸ h.2.2
  have hn := length_le_size s hv
  unfold size at hn
  exact ⟨s, enumerate_complete d _ s 0 _ _ (by omega) hv hs (by simp) hl hr, hp⟩

/-- Choice counts for missing the left endpoint, the right endpoint, and both.
    The denominator is all independent assignments to the represented isolates. -/
def miss (d : Nat) (l : Profile) : Nat :=
  choices l (fun q => d-q.1) + choices l (fun q => d-q.2) - choices l (fun q => d-q.1-q.2)

def denominator (d : Nat) (l : Profile) := d^l.length

/-- The expected cost of this edge is at most its assigned charge. Units are
    multiplied by three to account for a third-share of a blue vertex. -/
def paid (P : Params) (l : Profile) : Prop :=
  let s := size l
  3*P.T*miss P.d l ≤
    (6*P.w + 3*s*(P.b 2-P.b 1) + (2*(P.d-1)-s)*P.b 3)*denominator P.d l

instance (P : Params) (l : Profile) : Decidable (paid P l) := by unfold paid; infer_instance

def floors : Row → List (Nat × Nat)
  | .four => [(0,1),(0,1),(0,1),(0,1),(7,64),(13,64),(9,32)]
  | .five => [(0,1),(0,1),(0,1),(0,1),(0,1),(9,125),(18,125),(29,125),(38,125)]
  | .six => [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(91,1296),(91,648),(23,108),(89,324),(53,162)]

def floorAt (r : Row) (s : Nat) := (floors r)[s]?.getD (0,1)

def floorHolds (r : Row) (l : Profile) : Prop :=
  let (a,b) := floorAt r (size l)
  let den := denominator r.params.d l
  b * miss r.params.d l + a * den ≤ b * den

instance (r : Row) (l : Profile) : Decidable (floorHolds r l) := by unfold floorHolds; infer_instance

def floorAttained (r : Row) (s : Nat) (l : Profile) : Prop :=
  let (a,b) := floorAt r s
  let den := denominator r.params.d l
  size l = s ∧ b * miss r.params.d l + a * den = b * den

instance (r : Row) (s : Nat) (l : Profile) : Decidable (floorAttained r s l) := by
  unfold floorAttained; infer_instance

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

theorem profile_counts (r : Row) :
    (allProfiles r.params.d).length = (match r with | .four => 30 | .five => 245 | .six => 598) := by
  cases r <;> decide +kernel

theorem profile_table (r : Row) :
    ∀ l ∈ allProfiles r.params.d, paid r.params l ∧ floorHolds r l := by
  cases r <;> decide +kernel

theorem table_attained (r : Row) :
    ∀ s ∈ List.range (2*r.params.d-1), ∃ l ∈ allProfiles r.params.d, floorAttained r s l ∧ Admissible r.params.d l := by
  cases r <;> decide +kernel

theorem every_admissible_edge_paid (r : Row) (l : Profile) (h : Admissible r.params.d l) :
    paid r.params l ∧ floorHolds r l := by
  obtain ⟨s,hs,hp⟩ := admissible_enumerated h
  have hc := profile_table r s hs
  have hsize : size s = size l := by simp [size, perm_total hp]
  have hmiss : miss r.params.d s = miss r.params.d l := by simp [miss, perm_choices hp]
  simpa only [paid, floorHolds, hsize, hmiss, denominator, hp.length_eq] using hc

end Domination.Profiles
