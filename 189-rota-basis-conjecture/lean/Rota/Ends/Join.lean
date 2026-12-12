import Rota.Ends.Apply

/-! Recombining the one-element part and four-element part of each row. -/
namespace Rota.Ends
open Set Initial Reduction Matroid Split

def small (z : Row → Point) : Color → Part := five ∅ ∅ {z 2} {z 0} {z 1}
def assemble (a : FourRows) (z : Row → Point) : Row → Color → Point :=
  three (five (a 0 0) (a 0 1) (a 0 2) (z 0) (a 0 3))
    (five (a 1 0) (a 1 1) (a 1 3) (a 1 2) (z 1))
    (five (a 2 0) (a 2 1) (z 2) (a 2 3) (a 2 2))

theorem range4 (f : Col → Point) : range f = {f 0,f 1,f 2,f 3} := by
  ext x
  simp only [mem_range,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩

theorem row_assemble (a : FourRows) (z : Row → Point) (i) :
    range (assemble a z i) = insert (z i) (range (a i)) := by
  rw [range5,range4]
  fin_cases i <;> ext x <;> norm_num [assemble,three,five] <;> tauto

theorem col_assemble (a : FourRows) (z : Row → Point) (j) :
    range (fun i => assemble a z i j) = groups a j ∪ small z j := by
  rw [range3]
  fin_cases j <;> ext x <;> norm_num [assemble,groups,small,three,five,range3] <;> tauto

variable {M : Board} {K T H : Part} {A B : Color → Part} {a : FourRows} {z : Row → Point}

theorem one_contribution (span : ∀ i, M.closure (K ∪ {z i}) = M.closure T) :
    Contribution M K T (small z) := by
  intro X
  have eq (i) : rk M (X ∪ K ∪ {z i}) = rk M (X ∪ T) := by
    rw [union_assoc,← right_cl M X (K ∪ {z i}),span,right_cl]
  rw [split_sum]
  change 3 * rk M (X ∪ T) + 2 * rk M (X ∪ K) ≤ rk M (X ∪ K ∪ ∅) + (rk M (X ∪ K ∪ ∅) +
    (rk M (X ∪ K ∪ {z 2}) + (rk M (X ∪ K ∪ {z 0}) + rk M (X ∪ K ∪ {z 1}))))
  rw [union_empty,eq,eq,eq]
  omega

theorem combine (h : Input M) (inH : ∀ i, A i ⊆ M.closure H)
    (lo : Contribution M ∅ H A) (hi : Contribution M H univ B) :
    Prefix.Enough M (fun j => A j ∪ B j) := by
  intro X
  have first := lo X
  have second := hi X
  have full : rk M univ = 5 := by rw [rk,M.eRk_univ_eq,h.1]; rfl
  rw [union_empty] at first
  rw [union_univ,full] at second
  have le (i) : rk M (X ∪ A i) + rk M (X ∪ H ∪ B i) ≤
      rk M (X ∪ (A i ∪ B i)) + rk M (X ∪ H) := by
    have m := submod M (X ∪ (A i ∪ B i)) (X ∪ M.closure H)
    have sub := inH i
    have a := rk_mono M (show X ∪ A i ⊆ (X ∪ (A i ∪ B i)) ∩ (X ∪ M.closure H) by grind)
    have b := rk_mono M (show X ∪ H ∪ B i ⊆ X ∪ (A i ∪ B i) ∪ (X ∪ M.closure H) by
      have := h.inside H; grind)
    rw [right_cl M X H] at m
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => le j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  change 15 + 2 * rk M X ≤ ∑ j, rk M (X ∪ (A j ∪ B j))
  omega

theorem small_in (inc : ∀ i, z i ∈ M.closure H) : ∀ j, small z j ⊆ M.closure H := by
  intro j
  fin_cases j <;> first | exact empty_subset _ | exact singleton_subset_iff.mpr (inc _)

theorem groups_in (inc : ∀ i j, a i j ∈ H) : ∀ j, groups a j ⊆ H := by
  intro j
  have pairIn (i j k l) : ({a i j,a k l} : Part) ⊆ H :=
    insert_subset_iff.mpr ⟨inc _ _,singleton_subset_iff.mpr (inc _ _)⟩
  fin_cases j
  · exact range_subset_iff.mpr (fun i => inc i 0)
  · exact range_subset_iff.mpr (fun i => inc i 1)
  · exact pairIn _ _ _ _
  · exact pairIn _ _ _ _
  exact pairIn _ _ _ _

theorem ready (h : Input M) (Y : Row → Part) (base : ∀ i, M.IsBase (Y i))
    (rows : ∀ i, insert (z i) (range (a i)) = Y i)
    (enough : Prefix.Enough M (fun j => groups a j ∪ small z j)) :
    Prefix.Ready M Y (assemble a z) := by
  apply Prefix.ready_of_enough h.1 base (fun i => (row_assemble a z i).trans (rows i))
  simpa only [col_assemble] using enough

end Rota.Ends
