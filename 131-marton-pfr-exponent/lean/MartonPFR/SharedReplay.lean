import MartonPFR.MatrixReplay

namespace MartonPFR.Certificate

def rescaleS (r : SparseRow) : SparseRow :=
  r.map fun p => (p.1,if p.1=2 then p.2*2 else p.2)

theorem rescaleS_value (r : SparseRow) (x : Nat → ℝ) :
    sparseValue (rescaleS r) x = sparseValue r (fun i => if i=2 then 2*x i else x i) := by
  induction r with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨j,a⟩ := p
    change ((if j=2 then a*2 else a : ℤ):ℝ)*x j + sparseValue (rescaleS t) x = _
    rw [ih]
    by_cases h : j=2 <;> simp [sparseValue,h]
    ring

def MatrixReplay.sharedCheck (w : MatrixReplay) (rows : Array SparseRow) (width : Nat) (term : Nat → SparseRow) : Prop :=
  w.map.size = width ∧ 0 < rows.size ∧
  ∀ i : Fin rows.size,
    rows[i].all (fun p => p.1 < width) = true ∧
    if i.val = 0 then sameRow (rescaleS (mappedRow w.map rows[i])) w.target = true else
      0 < w.factors[i.val]?.getD 0 ∧
      sameRow (scaledRow (w.factors[i.val]?.getD 0) (rescaleS (mappedRow w.map rows[i]))) (term i) = true

instance MatrixReplay.sharedCheckDecidable (w : MatrixReplay) (rows : Array SparseRow) (width : Nat)
    (term : Nat → SparseRow) : Decidable (w.sharedCheck rows width term) := by unfold MatrixReplay.sharedCheck; infer_instance

theorem MatrixReplay.sharedSound {cols rows : Array SparseRow} {weights : Array Nat}
    (ht : isTranspose cols rows = true) (hs : rows.size = weights.size)
    (matrix : ∀ (x : Fin cols.size → ℝ), (∀ i, 0 < i → i < weights.size → 0 ≤ evaluate cols x i) →
      evaluate cols x 0 ≤ 0)
    (w : MatrixReplay) (term : Nat → SparseRow) (hw : w.sharedCheck rows cols.size term)
    (x : Nat → ℝ) (proved : ∀ i : Fin rows.size, i.val ≠ 0 → 0 ≤ sparseValue (term i) x) :
    sparseValue w.target x ≤ 0 := by
  obtain ⟨_,hz,checks⟩ := hw
  let val := fun j : Fin cols.size => (fun i => if i=2 then 2*x i else x i) (w.map[j.val]?.getD 0)
  have he (i : Fin rows.size) : evaluate cols val i = sparseValue (rescaleS (mappedRow w.map rows[i])) x := by
    rw [evaluate_sparse ht,rescaleS_value,mappedRow_value]
    unfold sparseValue
    congr 1
    apply List.map_congr_left
    intro p hp
    have H : p.1 < cols.size := of_decide_eq_true (List.all_eq_true.mp (checks i).1 p hp)
    simp [padded,val,H]
  have result := matrix val (fun i hi hsize => by
    let j : Fin rows.size := ⟨i,hs ▸ hsize⟩
    have E := (checks j).2
    rw [ite_eq_right hi.ne'] at E
    rw [he j]
    exact row_nonnegative_of_match E.1 E.2 _ (proved j hi.ne'))
  let j : Fin rows.size := ⟨0,hz⟩
  have E := (checks j).2
  rw [ite_eq_left rfl] at E
  rw [he j,sameRow_value E] at result
  exact result

end MartonPFR.Certificate
