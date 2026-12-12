import ES7.Transfer
import ES7.EncodeF3
import ES7.EncodeF4
import ES7.EncodeF5
import ES7.EncodeF6
import ES7.EncodeF7
import ES7.EncodeF8
import ES7.EncodeF9
import ES7.EncodeF10
import ES7.EncodeF11
import ES7.EncodeJ1
import ES7.EncodeJ2
import ES7.EncodeJ3
import ES7.EncodeJ4
import ES7.EncodeJ5
import ES7.EncodeJ6
import ES7.EncodeJ7
import ES7.EncodeJ8
import ES7.EncodeJ9

/-! Each valuation supplies the very same conjunction refuted in the corresponding
certificate module. The only parameter of the split is the number of high points. -/
namespace ES7

private theorem inputsF (h : ℕ) (lo : 3 ≤ h) (hi : h < 12)
    (D : Contact false h) : ∃ v, FInput h v := by
  have cases' : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨F3.meaning D,F3.satisfies D⟩
  · exact ⟨F4.meaning D,F4.satisfies D⟩
  · exact ⟨F5.meaning D,F5.satisfies D⟩
  · exact ⟨F6.meaning D,F6.satisfies D⟩
  · exact ⟨F7.meaning D,F7.satisfies D⟩
  · exact ⟨F8.meaning D,F8.satisfies D⟩
  · exact ⟨F9.meaning D,F9.satisfies D⟩
  · exact ⟨F10.meaning D,F10.satisfies D⟩
  · exact ⟨F11.meaning D,F11.satisfies D⟩

private theorem inputsJ (h : ℕ) (lo : 1 ≤ h) (hi : h < 10)
    (D : Contact true h) : ∃ v, JInput h v := by
  have cases' : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨J1.meaning D,J1.satisfies D⟩
  · exact ⟨J2.meaning D,J2.satisfies D⟩
  · exact ⟨J3.meaning D,J3.satisfies D⟩
  · exact ⟨J4.meaning D,J4.satisfies D⟩
  · exact ⟨J5.meaning D,J5.satisfies D⟩
  · exact ⟨J6.meaning D,J6.satisfies D⟩
  · exact ⟨J7.meaning D,J7.satisfies D⟩
  · exact ⟨J8.meaning D,J8.satisfies D⟩
  · exact ⟨J9.meaning D,J9.satisfies D⟩

theorem encode (S : Finset Point) (gp : GeneralPosition S) (no : ¬ HasHeptagon S)
    (F : Frame S) : Encoding S F := by
  constructor
  · intro K W e lo hi pat
    obtain ⟨D⟩ := pat.contact gp no lo
    exact inputsF _ lo hi D
  intro K W a b z lo hi pat
  obtain ⟨D⟩ := pat.contact gp no lo
  exact inputsJ _ lo hi D

/-- Seventy-two points in general position contain a convex heptagon. -/
theorem convex_seven_of_72 (S : Finset (ℝ × ℝ)) (size : 72 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S :=
  convex_seven_of_encoding encode S size gp

/-- The same result with the determinant hypothesis and the subset written out. -/
theorem erdos_szekeres_seven (S : Finset (ℝ × ℝ)) (size : 72 ≤ S.card)
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : ℝ × ℝ)) :=
  convex_seven_of_72 S size gp

end ES7
