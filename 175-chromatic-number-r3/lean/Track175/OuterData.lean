module

public import Track175.Outer
public import Track175.Front

@[expose] public section

namespace Track175.Record
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def outerOne (q : Term) : Totals :=
  ⟨q.1.valid, 0, q.2*q.1.even, q.2*q.1.odd, outerCost q.1 q.2⟩

def book {α : Type} (f : α → Totals) : List α → Totals
  | [] => nil
  | q :: qs => join (f q) (book f qs)

theorem outer_data : book (book (book outerOne)) chunks =
    ⟨true, 0, -38777820464, -45687400404, 2197208521⟩ := by decide +kernel

noncomputable section

theorem outer_charge (a : Atom) (c : ℤ) (hp : 0 < a.outer.2) :
    |(c:ℝ)| * ((a.outer.1:ℝ)/a.outer.2) ≤ (outerCost a c:ℝ) := by
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp : 0 < (a.outer.2:ℝ))]
  have hh : c.natAbs*a.outer.1 ≤ outerCost a c * a.outer.2 := by
    unfold outerCost
    rw [add_mul, one_mul, mul_comm (_ / _)]
    have := Nat.mod_lt (c.natAbs * a.outer.1) hp
    have := Nat.mod_add_div (c.natAbs * a.outer.1) a.outer.2
    omega
  simpa only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr hh

def Lower (t x : ℝ) (s : Totals) : Prop :=
  s.valid = true → s.even*cos t^2 + s.odd*sin t^2 - s.cost ≤ x

theorem term_lower {t : ℝ} (ht : 13600 ≤ t) (q : Term) :
    Lower t (valueOf t q) (outerOne q) := by
  intro hv
  obtain ⟨hp,he⟩ := q.1.outer_error hv ht
  have hh := (mul_le_mul_of_nonneg_left he (abs_nonneg (q.2:ℝ))).trans (outer_charge q.1 q.2 hp)
  rw [← abs_mul, abs_le, Atom.main] at hh
  simp only [outerOne, valueOf, Int.cast_mul]
  linarith

theorem book_lower {α : Type} {t : ℝ} {f : α → Totals} {v : α → ℝ}
    (h : ∀ q, Lower t (v q) (f q)) (qs : List α) :
    Lower t (addUp v qs) (book f qs) := by
  induction qs with
  | nil => simp [Lower, book, addUp, nil]
  | cons q qs ih =>
    simp only [Lower, book, join, Bool.and_eq_true, addUp, Int.cast_add, Nat.cast_add]
    rintro ⟨hv,hw⟩
    linarith only [h q hv, ih hw]

theorem outer {t : ℝ} (ht : 13600 ≤ t) : 0 ≤ witness t := by
  have he := book_lower (book_lower (book_lower (term_lower ht))) chunks
  rw [outer_data, ← sum_value, Lower] at he
  norm_num at he
  unfold witness
  nlinarith only [he, sin_sq_add_cos_sq t, sq_nonneg (13819159880 * cos t + 3136164011)]

theorem interior_iff : Interior ↔ ∀ t : ℝ, 49/500 < t → t < 13600 → 0 ≤ witness t := by
  constructor
  · intro h t ht hu
    exact h t (by linarith) (by linarith)
  · intro h t ht _
    rcases le_or_gt t (49/500) with h1|h1
    · exact front ht.le h1
    rcases lt_or_ge t 13600 with h2|h2
    · exact h t h1 h2
    · exact outer h2

end
end Track175.Record
