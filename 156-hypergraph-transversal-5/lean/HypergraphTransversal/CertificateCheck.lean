import HypergraphTransversal.Profiles

namespace HypergraphTransversal.Profiles

namespace CertificateCheck

private def limitFast (k L I A j : Nat) :=
  if L < k-j then 0 else
    if j*(k-j) = 0 then I/j else min (I/j) (A/(j*(k-j)))

private def final (k I : Nat) : List Profile :=
  if I%k=0 then [[(k,I/k)]] else []

private theorem enumerate_last (k L I A : Nat) (hk : k>0) :
    enumerate k L [k] I A = final k I := by
  change (List.range (limitFast k L I A k + 1)).flatMap
    (fun z => (if I-k*z=0 then ([[]] : List Profile) else []).map ((k,z) :: ·)) = _
  simp only [limitFast, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.mul_zero]
  let f := fun z => (if I-k*z=0 then ([[]] : List Profile) else []).map ((k,z) :: ·)
  change (List.range (I/k+1)).flatMap f = _
  rw [List.range_succ, List.flatMap_append]
  have hprefix : (List.range (I/k)).flatMap f = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro z hz
    have hlt := Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hz) hk
    have hle := Nat.mul_div_le I k
    simp [f, show I-k*z ≠ 0 by omega]
  have hlast : I-k*(I/k) = I%k := by
    have := Nat.mod_add_div I k
    omega
  rw [hprefix]
  simp [f,final,hlast]
  split <;> simp

private def count (p : Profile) := (p.map Prod.snd).sum

private theorem length_expand (p : Profile) : (expand p).length = count p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨j,z⟩ := x
    simp [expand,count] at *

private def hits (r : Row) (p : Profile) (j z : Nat) :=
  let B := (r.D*(r.k-1)+1-r.t)/2
  let R := repeatBound r.k r.D r.t p
  max 1 (j*(r.D-1)+1-min (j*B/2) ((B+1)*R/(2*z)))

private def candidate (r : Row) (p : Profile) (j z : Nat) :=
  let A := expand p
  let rest := (A.erase j).take (A.length - hits r p j z)
  j + greedy rest (r.t-j) rest.length

private theorem fold_le (xs : Profile) (c : Nat → Nat → Nat) (a : Nat) :
    xs.foldl (fun b (j,z) => if z=0 then b else min b (c j z)) a ≤ a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨j,z⟩ := x
    apply Nat.le_trans (ih _)
    by_cases hz : z = 0 <;> simp [hz,Nat.min_le_left]

private theorem fold_le_entry (xs : Profile) (c : Nat → Nat → Nat) (a : Nat)
    (h : (j,z) ∈ xs) (hz : z ≠ 0) :
    xs.foldl (fun b (j,z) => if z=0 then b else min b (c j z)) a ≤ c j z := by
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | he
    · subst x
      apply Nat.le_trans (fold_le xs c _)
      simp [hz,Nat.min_le_right]
    · exact ih _ he

private theorem cost_le_entry (r : Row) (p : Profile) (h : (j,z) ∈ p) (hz : z ≠ 0) :
    coverCost r.k r.D r.t p ≤ candidate r p j z :=
  fold_le_entry p (candidate r p) _ h hz

private theorem greedy_le_length (A : List Nat) (hpos : ∀ a ∈ A, 0 < a) (u b : Nat)
    (hb : b ≤ u) (hA : b ≤ A.length) : greedy A u b ≤ b := by
  induction u generalizing b with
  | zero => have := Nat.eq_zero_of_le_zero hb; subst b; simp [greedy]
  | succ u ih =>
    cases b with
    | zero => simp [greedy]
    | succ b =>
      let N := ((A.take (b+1)).map (fun a => min a (u+1))).sum
      have hN : 0 < N := by
        cases A with
        | nil => simp at hA
        | cons a A =>
          have := hpos a (by simp)
          simp [N]
          omega
      have hhit : 1 ≤ (N+u)/(u+1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have recBound := ih (b+1-(N+u)/(u+1)) (by omega) (by omega)
      simp only [greedy, Nat.add_one_ne_zero, ↓reduceIte]
      change 1 + greedy A u (b+1 - (N+u)/(u+1)) ≤ b+1
      omega

/-- An upper bound from one source trace and at most one selection per residual trace.
    Checking this sufficient inequality avoids evaluating the greedy recurrence except
    on a single profile attaining the minimum in each row. -/
def check (r : Row) (gap : Nat) (p : Profile) : Bool :=
  let m := count p
  let j := r.k
  let z := (p.lookup j).getD 0
  let b := m - hits r p j z
  (p.all fun x => 0 < x.1) && decide (0 < z ∧ b ≤ r.t-j ∧
    r.denom*(j+b) + gap ≤ r.t*r.weight+(r.k*m-r.D*r.t)*r.step)

private theorem check_sound {r : Row} {p : Profile} {gap : Nat}
    (h : check r gap p = true) : (gap : Int) ≤ r.surplus p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos,hz,hu,hprice⟩ := h
  let j := r.k
  let z := (p.lookup j).getD 0
  have hm : (j,z) ∈ p := by
    cases hp : p.lookup j with
    | none => change 0 < (p.lookup j).getD 0 at hz; simp [hp] at hz
    | some z' =>
      have hz' : z = z' := by simp [z,hp]
      rw [hz']
      obtain ⟨l₁,l₂,hp',_⟩ := List.lookup_eq_some_iff.mp hp
      rw [hp']
      simp
  have hc := cost_le_entry r p hm (by exact Nat.ne_of_gt hz)
  let A := expand p
  let rest := (A.erase j).take (A.length - hits r p j z)
  have hlen : rest.length ≤ count p - hits r p j z := by
    simp only [rest,A,List.length_take,length_expand]
    exact Nat.min_le_left _ _
  have hpos' : ∀ a ∈ rest, 0 < a := by
    intro a ha
    have hmem : a ∈ expand p := List.mem_of_mem_erase (List.mem_of_mem_take ha)
    obtain ⟨⟨a',z'⟩,hp,ha'⟩ := List.mem_flatMap.mp hmem
    have he := (List.mem_replicate.mp ha').2
    have hlt := List.all_eq_true.mp hpos (a',z') hp
    simpa [he] using hlt
  have hg := greedy_le_length rest hpos' (r.t-j) rest.length (Nat.le_trans hlen hu) (Nat.le_refl _)
  change coverCost r.k r.D r.t p ≤ j + greedy rest (r.t-j) rest.length at hc
  have bound : coverCost r.k r.D r.t p ≤ j + (count p - hits r p j z) := by omega
  have paid := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left r.denom bound) gap) hprice
  unfold Row.surplus Row.payment
  rw [length_expand]
  omega

/-- The sum of the cardinalities of two successful batches. -/
private def combine : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

private def summary (f : Profile → Bool) (xs : List Profile) :=
  if xs.all f then some xs.length else none

private theorem summary_append (f : Profile → Bool) (xs ys : List Profile) :
    summary f (xs++ys) = combine (summary f xs) (summary f ys) := by
  cases hx : xs.all f <;> cases hy : ys.all f <;> simp [summary,hx,hy,combine]

private theorem summary_map (f : Profile → Bool) (g : Profile → Profile) (xs : List Profile) :
    summary f (xs.map g) = summary (fun p => f (g p)) xs := by
  simp [summary,List.all_map,Function.comp_def]

private theorem summary_flatMap {α : Type} (f : Profile → Bool) (g : α → List Profile)
    (xs : List α) : summary f (xs.flatMap g) =
    xs.foldr (fun z acc => combine (summary f (g z)) acc) (some 0) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [List.flatMap_cons,List.foldr_cons,summary_append,ih]

private def run (k L : Nat) : List Nat → Nat → Nat → (Profile → Bool) → Option Nat
  | [], I, _, f =>
    if I%k=0 then (if f [(k,I/k)] then some 1 else none) else some 0
  | j :: js, I, A, f =>
    (List.range (limitFast k L I A j + 1)).foldr (fun z acc =>
      combine (run k L js (I-j*z) (A-j*(k-j)*z) (fun p => f ((j,z)::p))) acc) (some 0)

private theorem run_eq (k L : Nat) (js : List Nat) (I A : Nat) (f : Profile → Bool)
    (hk : k > 0) : run k L js I A f = summary f (enumerate k L (js ++ [k]) I A) := by
  induction js generalizing I A f with
  | nil =>
    simp only [List.nil_append,enumerate_last k L I A hk]
    by_cases h : I%k=0 <;> simp [run,summary,final,h]
  | cons j js ih =>
    simp only [run,List.cons_append,enumerate,summary_flatMap,summary_map,ih]
    rfl

def runRow (r : Row) (gap : Nat) :=
  let L := r.D*(r.k-1)+1-r.t
  run r.k L (List.range' 1 (r.k-1)) (r.D*r.t) (r.t*L) (check r gap)

def valid (r : Row) (p : Profile) : Bool :=
  let L := r.D*(r.k-1)+1-r.t
  decide (p.map Prod.fst = List.range' 1 r.k ∧ incidences p = r.D*r.t ∧ slots r.k p ≤ r.t*L) &&
    (p.all fun (j,z) => decide (z=0 ∨ r.k-j ≤ L))

private theorem valid_mem (r : Row) (p : Profile) (h : valid r p = true) : p ∈ r.profiles := by
  apply (r.exhaustive _).mpr
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hi,ha⟩,hp⟩ := h
  refine ⟨hs,hi,ha,?_⟩
  intro j z hm hz
  have hh := of_decide_eq_true (List.all_eq_true.mp hp (j,z) hm)
  rcases hh with h0 | hle
  · omega
  · exact hle

theorem certificate_of_checks (r : Row) (count gap : Nat) (attaining : Profile)
    (hk : 0 < r.k) (ok : runRow r gap = some count) (hm : valid r attaining = true)
    (exactGap : r.surplus attaining = (gap : Int)) :
    r.certificate count gap := by
  unfold runRow at ok
  rw [run_eq _ _ _ _ _ _ hk] at ok
  have hcols : List.range' 1 (r.k-1) ++ [r.k] = List.range' 1 r.k := by
    cases h : r.k with
    | zero => omega
    | succ k => simp [List.range'_1_concat, Nat.add_comm]
  rw [hcols] at ok
  change summary (check r gap) r.profiles = some count at ok
  unfold summary at ok
  split at ok
  next hall =>
    refine ⟨Option.some.inj ok,List.min?_eq_some_iff.mpr ⟨?_,?_⟩⟩
    · exact List.mem_map.mpr ⟨attaining,valid_mem r attaining hm,exactGap⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact check_sound (List.all_eq_true.mp hall p hp)
  next => contradiction

end CertificateCheck
end HypergraphTransversal.Profiles
