module

public import HerzogSchonheim.Geometric
public import HerzogSchonheim.DivisorRow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The changes of exponents at five and seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset

noncomputable def axis (n p : ℕ) (r : ℚ) (hr : 0 < r) (hu : r < 1) : Axis where
  r := r
  pos := hr
  lt := hu
  cap := n.factorization p + 1
  level := fun d => d.factorization p
  add := by
    intro a b ha hb
    rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]

noncomputable def plain (n p : ℕ) :=
  axis n p ((max 2 p : ℕ) : ℚ)⁻¹ (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < max 2 p from lt_of_lt_of_le
      (by decide : 1 < 2) (le_max_left _ _))))

noncomputable def ordinary (n : ℕ) (S : Finset ℕ) := S.toList.map (plain n)

noncomputable def moved (both : Bool) (d : ℕ) := d.factorization 2 + d.factorization 5 +
  if both then d.factorization 7 else 0

noncomputable def first (n : ℕ) (both : Bool) : Axis where
  r := 1/2
  pos := by norm_num
  lt := by norm_num
  cap := moved both n + 1
  level := moved both
  add := by
    intro a b ha hb
    cases both <;> simp [moved,Nat.factorization_mul ha.ne' hb.ne'] <;> omega

noncomputable def five (n : ℕ) := axis n 5 (2/5) (by norm_num) (by norm_num)
noncomputable def seven (n : ℕ) := axis n 7 (2/7) (by norm_num) (by norm_num)

noncomputable def theta (n : ℕ) : Box :=
  first n false :: five n :: ordinary n ((n.primeFactors.erase 2).erase 5)

noncomputable def psi (n : ℕ) : Box :=
  first n true :: five n :: seven n :: ordinary n (((n.primeFactors.erase 2).erase 5).erase 7)

variable {n d : ℕ} {S : Finset ℕ}

theorem fit_plain (hn : 0 < n) (hd : d ∣ n) (S : Finset ℕ) : Fits (ordinary n S) d := by
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hd hn).ne' hn.ne').mpr hd p)

theorem fit_moved (hn : 0 < n) (hd : d ∣ n) : Fits (theta n) d ∧ Fits (psi n) d := by
  have he := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hd hn).ne' hn.ne').mpr hd
  have hh (both : Bool) : (first n both).level d < (first n both).cap := by
    apply Nat.lt_succ_of_le
    unfold moved
    exact Nat.add_le_add (Nat.add_le_add (he _) (he _)) (by cases both <;> simp [he 7])
  constructor
  · intro a ha
    simp only [theta,List.mem_cons] at ha
    rcases ha with rfl | rfl | h
    · exact hh _
    · exact Nat.lt_succ_of_le (he _)
    exact fit_plain hn hd _ a h
  intro a ha
  simp only [psi,List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | h
  · exact hh _
  · exact Nat.lt_succ_of_le (he _)
  · exact Nat.lt_succ_of_le (he _)
  exact fit_plain hn hd _ a h

theorem wt_plain (hs : S ⊆ n.primeFactors) (d : ℕ) :
    wt (ordinary n S) d = ∏ p ∈ S, (p:ℚ)⁻¹ ^ d.factorization p := by
  unfold wt ordinary
  rw [List.map_map,prod_map_toList]
  exact prod_congr rfl fun p hp => by
    simp only [Function.comp_apply,plain,axis,max_eq_right (Nat.prime_of_mem_primeFactors (hs hp)).two_le]

theorem base_plain (hs : S ⊆ n.primeFactors) :
    base (ordinary n S) = ∏ p ∈ S, (1 - (p:ℚ)⁻¹) := by
  unfold base ordinary
  rw [List.map_map,prod_map_toList]
  exact prod_congr rfl fun p hp => by
    simp only [Function.comp_apply,plain,axis,max_eq_right (Nat.prime_of_mem_primeFactors (hs hp)).two_le]

theorem prod_inv (hn : 0 < n) (hd : d ∣ n) :
    (d:ℚ)⁻¹ = ∏ p ∈ n.primeFactors, (p:ℚ)⁻¹ ^ d.factorization p := by
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  have h : d = ∏ p ∈ n.primeFactors, p ^ d.factorization p := by
    apply (Nat.prod_primeFactors_pow_factorization hpos.ne').trans
    apply prod_subset (Nat.primeFactors_mono hd hn.ne')
    intro p hp hpd
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ d from fun he =>
      hpd ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors he hpos.ne')),pow_zero]
  have he := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [Nat.cast_prod,Nat.cast_pow] at he
  rw [he]
  simp only [inv_pow,prod_inv_distrib]

end HerzogSchonheim.Exponents
