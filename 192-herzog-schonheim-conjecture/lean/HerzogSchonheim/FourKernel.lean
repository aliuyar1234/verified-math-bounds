module

public import HerzogSchonheim.FourTail
import all HerzogSchonheim.NearPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The unmodified three-quarter bound for four primes above seven -/

public section
namespace HerzogSchonheim
open Finset
universe u v

private theorem sharper_prices {p m : ℕ} (hp : p.Prime) (hp' : 11 ≤ p)
    (h : p < m) (h' : m < 20) (hmax : ∀ q : ℕ, q.Prime → p ≤ q → q ≤ m → q ≤ p) :
    Certificate p m (2/11) := by
  have hs : ∀ a ∈ Ico 11 20, Nat.Prime a → a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 := by decide
  have he := hs p (mem_Ico.mpr ⟨hp',by omega⟩) hp
  have h13 := hmax 13 (by decide)
  have h17 := hmax 17 (by decide)
  have h19 := hmax 19 (by decide)
  have hu : (p = 11 ∧ m = 12) ∨ (p = 13 ∧ m = 14) ∨ (p = 13 ∧ m = 15) ∨
      (p = 13 ∧ m = 16) ∨ (p = 17 ∧ m = 18) := by omega
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨{12,22,33},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{14,26,91},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{15,39,65},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{16,120,26},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{18,34,51},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩

variable {G : Type u} [Group G] [Finite G] {n p : ℕ}

theorem four_kernel_price (hn : 0 < n) (hdiv : Nat.card G ∣ n) (h30 : 30^8 ∣ n)
    (hc : n.primeFactors.card ≤ 4) (hp : p.Prime) (hp11 : 11 ≤ p) (h7 : ¬7 ∣ n)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    {I : Type v} [Fintype I] (H : I → Subgroup (primeKernel p G)) (g : I → primeKernel p G)
    (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤) :
    cost n (indices H univ) ≤ 3/4 * rate n := by
  let A := primeKernel p G
  let D := indices H univ
  have ha : Nat.card A ∣ n := A.card_subgroup_dvd_card.trans hdiv
  have hd (d : ℕ) (h : d ∈ D) : d ∣ n := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (H i).index_dvd_card.trans ha
  have hl (i : I) := primeKernel_min hp (H i) (ht i)
  have hc' (d : ℕ) (h : d ∈ D) (e : ℕ) (he : e ∈ D) : ¬d.Coprime e := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    by_cases h : i = j
    · subst j
      exact Nat.not_coprime_of_dvd_of_dvd (lt_of_lt_of_le hp.one_lt (hl i)) dvd_rfl dvd_rfl
    exact P.not_coprime h
  have W := (make_tail hn h30 (by omega)).1
  have hr : 2/11 ≤ 3/4 * rate n := by linarith [(four_rates W hc h7).1]
  by_cases h : p ∈ D
  · have hcov : cost n D ≤ cost n {p} := by
      apply cost_cover
      intro d he
      exact ⟨p,mem_singleton_self _,not_not.mp (hp.coprime_iff_not_dvd.not.mp (hc' p h d he))⟩
    rw [cost_one hn (hd p h)] at hcov
    have hu := inv_anti₀ (by norm_num : (0:ℚ)<7) (show (7:ℚ) ≤ p by exact_mod_cast (show 7 ≤ p by omega))
    change cost n D ≤ 3/4 * rate n
    linarith
  have hm (i : I) : p < (H i).index :=
    lt_of_le_of_ne (hl i) (fun e => h (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  have hs (i : I) (hi : (H i).index < 2*p) (q : ℕ) (hq : q.Prime)
      (hpq : p ≤ q) (hqi : q ≤ (H i).index) : q ≤ p :=
    hmax q (hq.mem_primeFactors ((near_interval hp (primeKernel_min hp)
      (primeKernel_action hp _ (ht i)) (hm i) hi hpq hqi).trans ha) hn.ne')
  by_cases hlarge : ∀ d ∈ D, 20 ≤ d
  · exact four_tail W hc h7 hd hlarge hc'
  push Not at hlarge
  obtain ⟨d,hD,hlt⟩ := hlarge
  obtain ⟨i,_,rfl⟩ := mem_image.mp hD
  have hi : (H i).index < 2*p := by omega
  exact (P.small_action hp (primeKernel_min hp) (primeKernel_action hp _ (ht i))
    (hm i) hi hn ha (sharper_prices hp hp11 (hm i) hlt (hs i hi))).trans hr

end HerzogSchonheim
