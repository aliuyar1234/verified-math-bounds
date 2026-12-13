module

public import HerzogSchonheim.DivisorRow
public import HerzogSchonheim.HeadSlice
public import HerzogSchonheim.WithoutFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # A finite set of possible primes in the common-core quotient -/

public section
namespace HerzogSchonheim
open Finset
universe u v
namespace DivisorRow

private def slope (p q : ℕ) : ℚ :=
  if q = 2 then 708/1000 else if q = 3 then 578/1000 else if q = 5 then 448/1000
  else if q = p then 1/125 else 378/1000

private theorem slope_ok {p q : ℕ} (hp : 16900 ≤ p) (hq : q.Prime) :
    0 ≤ slope p q ∧ slope p q < 1 ∧ 1 ≤ (q:ℚ)*(slope p q)^2 := by
  by_cases h2 : q = 2
  · subst q; norm_num [slope]
  by_cases h3 : q = 3
  · subst q; norm_num [slope]
  by_cases h5 : q = 5
  · subst q; norm_num [slope]
  by_cases he : q = p
  · have hh : (16900:ℚ) ≤ q := by exact_mod_cast he.symm ▸ hp
    simp only [slope,ite_eq_right h2,ite_eq_right h3,ite_eq_right h5,ite_eq_left he]
    constructor
    · norm_num
    constructor
    · norm_num
    linarith
  have sm : ∀ q ∈ range 7, Nat.Prime q → q = 2 ∨ q = 3 ∨ q = 5 := by decide
  have hu : 7 ≤ q := le_of_not_gt fun h =>
    (sm q (mem_range.mpr h) hq).elim h2 (fun hor => hor.elim h3 h5)
  have hh : (7:ℚ) ≤ q := by exact_mod_cast hu
  simp only [slope,ite_eq_right h2,ite_eq_right h3,ite_eq_right h5,ite_eq_right he]
  exact ⟨by norm_num,by norm_num,by linarith⟩

private theorem total {n p : ℕ} (hp : 16900 ≤ p) (h : p ∈ n.primeFactors)
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hc : n.primeFactors.card ≤ 5) :
    (∏ q ∈ n.primeFactors, (1+slope p q)/(1-slope p q)) < 130 := by
  let A : Finset ℕ := {2,3,5,p}
  let T := n.primeFactors \ A
  let f (q : ℕ) := (1+slope p q)/(1-slope p q)
  have he2 : p ≠ 2 := by omega
  have he3 : p ≠ 3 := by omega
  have he5 : p ≠ 5 := by omega
  have hsub : A ⊆ n.primeFactors := insert_subset h2 (insert_subset h3
    (insert_subset h5 (singleton_subset_iff.mpr h)))
  have ht : T.card ≤ 1 := by
    have hu : A.card = 4 := by simp [A,Ne.symm he2,Ne.symm he3,Ne.symm he5]
    unfold T
    rw [card_sdiff_of_subset hsub,hu]
    omega
  have he : ∏ q ∈ T, f q ≤ 1378/622 := by
    rcases T.eq_empty_or_nonempty with h0 | h0
    · norm_num [h0]
    obtain ⟨q,hq⟩ := h0
    have ht' : T = {q} := by
      ext r
      exact ⟨fun hr => mem_singleton.mpr (card_le_one.mp ht r hr q hq),
        fun hr => (mem_singleton.mp hr).symm ▸ hq⟩
    have hm := (mem_sdiff.mp hq).2
    simp only [A,mem_insert,mem_singleton,not_or] at hm
    rw [ht',prod_singleton]
    norm_num [f,slope,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  change ∏ q ∈ n.primeFactors, f q < 130
  rw [← prod_sdiff hsub]
  have ha : ∏ q ∈ A, f q = 1708/292 * (1578/422 * (1448/552 * (126/124))) := by
    norm_num [A,prod_insert,Ne.symm he2,Ne.symm he3,Ne.symm he5,f,slope,he2,he3,he5]
  rw [ha]
  change (∏ q ∈ T, f q) * _ < _
  linarith

theorem limit {n m p : ℕ} (hn : 0 < n) (hm : m ∣ n) (h : p ∈ n.primeFactors)
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hc : n.primeFactors.card ≤ 5) (D : Finset ℕ)
    (hd : ∀ d ∈ D, d ∣ n ∧ p*m ≤ d)
    (hw : 1 ≤ ∑ d ∈ D, (d.gcd m : ℚ) / d) : p < 16900 := by
  by_contra! hp
  have hh := total hp h h2 h3 h5 hc
  have hu := estimate hn hm D (slope p) (fun _ hq => slope_ok hp (Nat.prime_of_mem_primeFactors hq))
    (s := 130) (by norm_num) (fun d hmem => ⟨(hd d hmem).1,by
      have hl := (Nat.mul_le_mul_right m hp).trans (hd d hmem).2
      exact_mod_cast (show 130^2*m ≤ d from hl)⟩)
  linarith

end DivisorRow

variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.contains_thirty [Finite G] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) : 30 ∣ Nat.card G := by
  have h6 := (P.remaining hc hi hn).2.2.1
  have h5 : 5 ∣ Nat.card G := by
    by_contra h
    exact repeated_iff.mp (five_primes_without_five h hn hc H g P) hi
  exact (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5

theorem IsPartition.prime_cap [Finite G] (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) (hcore : core H = ⊥)
    (p : ℕ) (hp : p ∈ (Nat.card G).primeFactors) : p < 16900 := by
  obtain ⟨m,D,_,hm,hd,hw⟩ := P.prime_witness hi hcore
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have h30 := P.contains_thirty hc hi hn
  exact DivisorRow.limit Nat.card_pos hm hp
    (Nat.prime_two.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
    (Nat.prime_three.mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
    ((by decide : Nat.Prime 5).mem_primeFactors (dvd_trans (by decide) h30) Nat.card_pos.ne')
    hn D hd hw

end HerzogSchonheim
