module

public import HerzogSchonheim.Fifth
import Mathlib.Tactic.Linarith

/-! # Exact two-layer bounds for the marked and unmarked lists -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p m : ℕ}

noncomputable def upper (A B : List ℕ) := valueList A 1 + (valueList B 1 - valueList A 1)/29

def OverlapCheck (A B : List ℕ) : Prop :=
  (∀ a ∈ A, a ∣ 210^8) ∧ checkList A 1 = true ∧
  (∀ b ∈ B, b ∣ 210^8) ∧ checkList B 1 = true ∧
  (∀ a ∈ A, ByList B a) ∧ valueList A 1 ≤ valueList B 1

noncomputable instance (A B : List ℕ) : Decidable (OverlapCheck A B) := by
  unfold OverlapCheck
  infer_instance

def LiftRow (R H A : List ℕ) (m : ℕ) : Prop :=
  OverlapCheck A R ∧ OverlapCheck (H++A) (H++R) ∧
  ∀ r ∈ R, 0 < r ∧ r ∣ 210^8 ∧ branch A [] [2,3,5,7] m 8 r = true

noncomputable instance (R H A : List ℕ) (m : ℕ) : Decidable (LiftRow R H A m) := by
  unfold LiftRow
  infer_instance

namespace Fifth
variable (W : Fifth n p)
include W

theorem computed {A B : List ℕ} (h : OverlapCheck A B) {D : Finset ℕ}
    (hu : ∀ d ∈ D, (∃ a ∈ A, Implies (theta n) d a) ∨ ∃ b ∈ B, Implies (theta n) d (b*p)) :
    density (theta n) D id ≤ upper A B := by
  obtain ⟨ha,hta,hb,htb,hab,hv⟩ := h
  exact W.overlap D A B ha hta hb htb hab hv hu

theorem move_divisor {r d : ℕ} (hr : r ∣ 210^8) (hd : d ∣ n) (hp : p ∣ d) (h : r ∣ d) :
    Implies (theta n) d (r*p) := by
  have hc : ¬p ∣ r := by
    intro ht
    have := W.large
    have hh := W.prime.dvd_of_dvd_pow (ht.trans hr)
    rcases W.prime.dvd_mul.mp (show p ∣ 6 * 35 from hh) with h | h
    · have := Nat.le_of_dvd (by decide) h;omega
    rcases W.prime.dvd_mul.mp (show p ∣ 5*7 from h) with h | h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  exact fun x => pass_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos hr (by decide)) W.prime.pos)
    (Nat.pos_of_dvd_of_pos hd W.pos)
    (((W.prime.coprime_iff_not_dvd.mpr hc).symm).mul_dvd_of_dvd_of_dvd h hp) x

theorem lift_two {R H A : List ℕ} {D M : Finset ℕ} (h : LiftRow R H A m)
    (hD : ∀ d ∈ D, d ∈ M ∨ ∃ a ∈ H, Implies (theta n) d a)
    (hM : ∀ d ∈ M, d ∣ n ∧ ByList R d ∧ m ≤ d) :
    density (theta n) D id ≤ upper (H++A) (H++R) ∧ density (theta n) M id ≤ upper A R := by
  have hs (d : ℕ) (hd : d ∈ M) : (∃ a ∈ A, Implies (theta n) d a) ∨
      ∃ b ∈ R, Implies (theta n) d (b*p) := by
    obtain ⟨hf,⟨r,hr,hrd⟩,hl⟩ := hM d hd
    obtain ⟨hp,hu,hv⟩ := h.2.2 _ hr
    by_cases h : p ∣ d
    · exact .inr ⟨_,hr,W.move_divisor hu hf h hrd⟩
    exact .inl (branch_sound hp hv (W.smooth hf h) hl (by simp)
      (Nat.pos_of_dvd_of_pos hf W.pos) hrd)
  refine ⟨W.computed h.2.1 ?_,W.computed h.1 hs⟩
  intro d hd
  rcases hD d hd with hh | ⟨a,ha,he⟩
  · rcases hs d hh with ⟨a,ha,he⟩ | ⟨b,hb,he⟩
    · exact .inl ⟨a,List.mem_append_right _ ha,he⟩
    exact .inr ⟨b,List.mem_append_right _ hb,he⟩
  exact .inl ⟨a,List.mem_append_left _ ha,he⟩



theorem omitted {A miss : List ℕ} (h : OverlapCheck A [14])
    (hc : branch A miss [2,3,5,7] m 8 14 = true)
    {D : Finset ℕ} (hd : ∀ d ∈ D, d ∣ n ∧ 14 ∣ d ∧ m ≤ d ∧ d ∉ miss) :
    ∀ d ∈ D, (∃ a ∈ A, Implies (theta n) d a) ∨ ∃ b ∈ [14], Implies (theta n) d (b*p) := by
  intro d hD
  obtain ⟨hf,hrd,hl,ho⟩ := hd _ hD
  by_cases hp : p ∣ d
  · exact .inr ⟨14,by simp,W.move_divisor (h.2.2.1 _ (by simp)) hf hp hrd⟩
  exact .inl (branch_sound (by decide : 0 < 14) hc (W.smooth hf hp) hl ho
    (Nat.pos_of_dvd_of_pos hf W.pos) hrd)

theorem adjoin {A R : List ℕ} {a : ℕ} (h : OverlapCheck (a::A) (a::R))
    {D M : Finset ℕ} (hD : ∀ d ∈ D, d ∈ M ∨ Implies (theta n) d a)
    (hh : ∀ d ∈ M, (∃ b ∈ A, Implies (theta n) d b) ∨ ∃ b ∈ R, Implies (theta n) d (b*p)) :
    density (theta n) D id ≤ upper (a::A) (a::R) := by
  refine W.computed h ?_
  intro d hd
  rcases hD d hd with h | h
  · rcases hh d h with ⟨b,hb,he⟩ | ⟨b,hb,he⟩
    · exact .inl ⟨b,List.mem_cons_of_mem _ hb,he⟩
    exact .inr ⟨b,List.mem_cons_of_mem _ hb,he⟩
  exact .inl ⟨a,List.mem_cons_self,h⟩

end Fifth
end HerzogSchonheim.Exponents
