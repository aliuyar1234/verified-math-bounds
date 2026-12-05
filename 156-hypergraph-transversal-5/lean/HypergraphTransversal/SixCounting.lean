import HypergraphTransversal.Counting

namespace HypergraphTransversal.Six

/-- Maximum size realized by a vertex-disjoint family of nine-point blocks. -/
noncomputable def packingMaximum (n : Nat) (P : Nat → Prop) : Nat := by
  classical
  exact (((List.range (n+1)).filter (fun j => decide (P j))).max?).getD 0

theorem packingMaximum_spec {P : Nat → Prop} (h0 : P 0) (n : Nat) :
    P (packingMaximum n P) ∧ ∀ j, j ≤ n → P j → j ≤ packingMaximum n P := by
  classical
  let L := (List.range (n+1)).filter fun j => decide (P j)
  have hm : 0 ∈ L := by simp [L,h0]
  have hne := List.ne_nil_of_mem hm
  obtain ⟨v,hv⟩ : ∃ v, L.max? = some v := by
    cases h : L.max? with
    | none => exact False.elim (hne (List.max?_eq_none_iff.mp h))
    | some v => exact ⟨v,rfl⟩
  have hmax := List.max?_eq_some_iff.mp hv
  have he : packingMaximum n P = v := by
    change L.max?.getD 0 = v
    simp [hv]
  rw [he]
  refine ⟨?_,fun j hj hp => hmax.2 j ?_⟩
  · have := (List.mem_filter.mp hmax.1).2
    simpa using this
  · apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega),by simpa using hp⟩

def classCount (H : Hypergraph n) (i : Nat) :=
  (List.finRange n).countP fun v => degree H v = i

def credit (d : Nat) : Nat :=
  (if d = 2 then 2 else 0) + (if d = 3 then 1 else 0)

def weight (d : Nat) := [0,45,56,64,72][d]?.getD 0

theorem credit_sum (H : Hypergraph n) :
    mass (List.finRange n) (fun v => credit (degree H v)) =
      2 * classCount H 2 + classCount H 3 := by
  unfold credit classCount
  rw [mass_add, ← mass_indicator, ← mass_indicator]
  simp only [decide_eq_true_eq]
  rw [← mass_mul]
  congr 1
  apply mass_congr
  intro v _
  split <;> decide

theorem flatten_length_nine (blocks : List α) (vertices : α → List β)
    (len : ∀ b ∈ blocks, (vertices b).length = 9) :
    (blocks.flatMap vertices).length = 9 * blocks.length := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    have h := ih (fun x hx => len x (by simp [hx]))
    simp [len _ (by simp : b ∈ b :: blocks), h, Nat.mul_succ, Nat.add_comm]

theorem packed_credit (H : Hypergraph n) (blocks : List α) (vertices : α → List (Fin n))
    (len : ∀ b ∈ blocks, (vertices b).length = 9)
    (disj : (blocks.flatMap vertices).Nodup)
    (degrees : ∀ b ∈ blocks, ∀ v ∈ vertices b, degree H v = 2 ∨ degree H v = 3) :
    9 * blocks.length ≤ 2 * classCount H 2 + classCount H 3 := by
  let xs := blocks.flatMap vertices
  have hsz : xs.length = 9 * blocks.length := flatten_length_nine blocks vertices len
  rw [← credit_sum, ← hsz, ← indicator_size (List.nodup_finRange _) disj
       (fun {_} _ => List.mem_finRange _)]
  apply mass_mono
  intro v _
  split
  · rename_i h
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp h
    rcases degrees _ hb v hv with hh | hh <;> simp [credit,hh]
  · omega

theorem weight_mono (i j : Nat) (hij : i ≤ j) (hj : j ≤ 4) : weight i ≤ weight j := by
  have h' : ∀ a b : Fin 5, a ≤ b → weight a.val ≤ weight b.val := by decide
  exact h' ⟨i,by omega⟩ ⟨j,by omega⟩ hij

theorem potential_identity (H : Hypergraph n) (hu : Uniform H 6)
    (hd : MaxDegree H 4) (active : ∀ v, 0 < degree H v) :
    potential H weight = 36*n + 54*H.edges.length + 2*classCount H 2 + classCount H 3 := by
  have hi (d : Nat) (hp : 0 < d) (hb : d ≤ 4) :
      weight d = 36 + 9*d + credit d := by
    have hex : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hex with rfl|rfl|rfl|rfl <;> decide
  change mass (List.finRange n) (fun v => weight (degree H v)) = _
  rw [mass_congr _ (fun v _ => hi _ (active v) (hd v)),mass_add,mass_add,mass_const,
      mass_mul,sum_degrees hu,credit_sum,List.length_finRange]
  omega

end HypergraphTransversal.Six

