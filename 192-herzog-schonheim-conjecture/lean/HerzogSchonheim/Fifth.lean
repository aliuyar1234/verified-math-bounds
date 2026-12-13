module

public import HerzogSchonheim.EighteenActive
public import HerzogSchonheim.DensityShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Counting the overlap with indices divisible by the fifth prime -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p : ℕ}

structure Fifth (n p : ℕ) : Prop where
  pos : 0 < n
  pad : 210^8 ∣ n
  prime : p.Prime
  large : 29 ≤ p
  primes : n.primeFactors = {2,3,5,7,p}

namespace Fifth
variable (W : Fifth n p)
include W

theorem h10 : 10 ∣ n := (by decide : 10 ∣ 210^8).trans W.pad
theorem scheme : Scheme (theta n) n := (theta_scheme W.pos W.h10).1
theorem dvd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [W.primes];simp)
theorem padded : 210^8*p ∣ n := by
  have hc : p.Coprime 210 := W.prime.coprime_iff_not_dvd.mpr fun h => by
    have := W.large
    rcases W.prime.dvd_mul.mp (show p ∣ 6*35 from h) with h | h
    · have := Nat.le_of_dvd (by decide) h;omega
    rcases W.prime.dvd_mul.mp (show p ∣ 5*7 from h) with h | h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  exact (hc.pow_right 8).symm.mul_dvd_of_dvd_of_dvd W.pad W.dvd

theorem inv : (p:ℚ)⁻¹ ≤ 1/29 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast W.large)

theorem rate_lb : 32/145 ≤ rate n := by
  have := W.large
  have hu : rate n = 8/35 * (1-(p:ℚ)⁻¹) := by
    have h2 : 2 ≠ p := by omega
    have h3 : 3 ≠ p := by omega
    have h5 : 5 ≠ p := by omega
    have h7 : 7 ≠ p := by omega
    rw [rate,W.primes]
    norm_num [h2,h3,h5,h7]
    ring
  linarith [W.inv]

theorem smooth {d : ℕ} (h : d ∣ n) (hp : ¬p ∣ d) (q : ℕ) (hq : q.Prime) (hd : q ∣ d) :
    q ∈ [2,3,5,7] := by
  have hh := hq.mem_primeFactors (hd.trans h) W.pos.ne'
  rw [W.primes] at hh
  have he : q ≠ p := fun e => hp (e ▸ hd)
  simpa [he] using hh

theorem tab (L : List ℕ) (hd : ∀ a ∈ L, a ∣ 210^8) (ht : checkList L 1 = true) :
    density (theta n) L.toFinset id = valueList L 1 :=
  theta_table W.scheme L (fun a h => (hd a h).trans W.pad) ht

theorem shift (L : List ℕ) (hd : ∀ a ∈ L, a ∣ 210^8) (ht : checkList L 1 = true) :
    density (theta n) L.toFinset (fun a => a*p) = (p:ℚ)⁻¹ * valueList L 1 := by
  have hu := W.scheme.2 _ W.dvd
  have he := density_shift (theta n) L.toFinset id W.prime.pos (fun i hi =>
    ⟨Nat.pos_of_dvd_of_pos (hd i (List.mem_toFinset.mp hi)) (by decide),
      (W.scheme.2 _ ((mul_dvd_mul_right (hd i (List.mem_toFinset.mp hi)) p).trans W.padded)).1⟩) hu.1
  rwa [hu.2,W.tab L hd ht] at he

theorem overlap (D : Finset ℕ) (A B : List ℕ)
    (ha : ∀ a ∈ A, a ∣ 210^8) (hta : checkList A 1 = true)
    (hb : ∀ b ∈ B, b ∣ 210^8) (htb : checkList B 1 = true)
    (hab : ∀ a ∈ A, ByList B a) (hv : valueList A 1 ≤ valueList B 1)
    (hu : ∀ d ∈ D, (∃ a ∈ A, Implies (theta n) d a) ∨ ∃ b ∈ B, Implies (theta n) d (b*p)) :
    density (theta n) D id ≤ valueList A 1 + (valueList B 1 - valueList A 1)/29 := by
  have hh : density (theta n) D id + density (theta n) A.toFinset (fun a => a*p) ≤
      density (theta n) A.toFinset id + density (theta n) B.toFinset (fun b => b*p) := by
    rw [density,density,density,density,← avg_add,← avg_add]
    apply avg_mono
    intro x
    have h1 : (∃ d ∈ D, Pass (theta n) (id d) x) →
        (∃ a ∈ A.toFinset, Pass (theta n) (id a) x) ∨ ∃ b ∈ B.toFinset, Pass (theta n) (b*p) x := by
      rintro ⟨d,h,hx⟩
      rcases hu d h with ⟨a,h,hh⟩ | ⟨b,h,hh⟩
      · exact .inl ⟨a,List.mem_toFinset.mpr h,hh x hx⟩
      exact .inr ⟨b,List.mem_toFinset.mpr h,hh x hx⟩
    have h2 : (∃ a ∈ A.toFinset, Pass (theta n) (a*p) x) →
        (∃ a ∈ A.toFinset, Pass (theta n) (id a) x) ∧ ∃ b ∈ B.toFinset, Pass (theta n) (b*p) x := by
      rintro ⟨a,h,hx⟩
      obtain ⟨b,hb',hba⟩ := hab _ (List.mem_toFinset.mp h)
      have hp := Nat.pos_of_dvd_of_pos (ha a (List.mem_toFinset.mp h)) (by decide)
      have hp' := Nat.mul_pos hp W.prime.pos
      exact ⟨⟨a,h,pass_dvd hp hp' (dvd_mul_right _ _) x hx⟩,⟨b,List.mem_toFinset.mpr hb',
        pass_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos hba hp) W.prime.pos) hp'
          (mul_dvd_mul_right hba _) x hx⟩⟩
    generalize (∃ d ∈ D, Pass (theta n) (id d) x) = H at *
    generalize (∃ a ∈ A.toFinset, Pass (theta n) (a*p) x) = K at *
    generalize (∃ a ∈ A.toFinset, Pass (theta n) (id a) x) = P at *
    generalize (∃ b ∈ B.toFinset, Pass (theta n) (b*p) x) = Q at *
    by_cases h : H <;> by_cases k : K <;> by_cases l : P <;> by_cases m : Q <;>
      simp_all [flag]
  rw [W.shift A ha hta,W.tab A ha hta,W.shift B hb htb] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right W.inv (sub_nonneg.mpr hv)]

end Fifth
end HerzogSchonheim.Exponents
