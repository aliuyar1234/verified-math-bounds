module

public import HerzogSchonheim.Prices
public import HerzogSchonheim.UnionIncrement

/-! # The additional divisibilities introduced by the two shifted coordinates -/

public section
namespace HerzogSchonheim.Exponents
open Finset
variable {c : Box} {a b n : ℕ}

theorem implies_of_levels (h : ∀ t ∈ c, t.level a ≤ t.level b) : Implies c b a := by
  intro x hx
  induction c generalizing x with
  | nil => trivial
  | cons t c ih =>
    cases x with
    | nil => exact False.elim hx
    | cons j x =>
      rw [Pass] at hx
      exact ⟨(h t List.mem_cons_self).trans hx.1,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ hx.2⟩

private theorem eq_away (hb : 0 < b) (h : a ∣ 2*b) {p : ℕ} (hp : p ≠ 2) :
    a.factorization p ≤ b.factorization p := by
  have h2 := Nat.mul_pos (by decide : 0 < 2) hb
  have he := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos h h2).ne' h2.ne').mpr h p
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hb.ne',Nat.prime_two.factorization,
    Finsupp.single_apply,Ne.symm hp] using he

theorem theta_implies (n : ℕ) (hb : 0 < b) (h : a ∣ 2*b)
    (ht : moved false a ≤ moved false b) : Implies (theta n) b a := by
  apply implies_of_levels
  intro t hmem
  simp only [theta,List.mem_cons] at hmem
  rcases hmem with rfl | rfl | hmem
  · exact ht
  · exact eq_away hb h (by decide : 5 ≠ 2)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
  exact eq_away hb h (mem_erase.mp (mem_of_mem_erase (mem_toList.mp hp))).1

theorem psi_implies (n : ℕ) (hb : 0 < b) (h : a ∣ 2*b)
    (ht : moved true a ≤ moved true b) : Implies (psi n) b a := by
  apply implies_of_levels
  intro t hmem
  simp only [psi,List.mem_cons] at hmem
  rcases hmem with rfl | rfl | rfl | hmem
  · exact ht
  · exact eq_away hb h (by decide : 5 ≠ 2)
  · exact eq_away hb h (by decide : 7 ≠ 2)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
  exact eq_away hb h (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hp)))).1

theorem shifted_five (n : ℕ) :
    (Implies (theta n) 15 6 ∧ Implies (theta n) 30 12) ∧
    (Implies (psi n) 15 6 ∧ Implies (psi n) 30 12) := by
  refine ⟨⟨theta_implies n ?_ ?_ ?_,theta_implies n ?_ ?_ ?_⟩,
    ⟨psi_implies n ?_ ?_ ?_,psi_implies n ?_ ?_ ?_⟩⟩ <;> decide +kernel

theorem shifted_seven (n : ℕ) :
    Implies (psi n) 28 8 ∧ Implies (psi n) 84 8 ∧ Implies (psi n) 84 24 := by
  refine ⟨psi_implies n ?_ ?_ ?_,psi_implies n ?_ ?_ ?_,psi_implies n ?_ ?_ ?_⟩ <;> decide +kernel

end HerzogSchonheim.Exponents
