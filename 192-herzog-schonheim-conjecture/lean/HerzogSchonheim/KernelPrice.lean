module

public import HerzogSchonheim.NearPrices
public import HerzogSchonheim.TailSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The unmodified arithmetic comparison inside the largest-prime kernel -/

@[expose] public section
namespace HerzogSchonheim
open Finset
universe u v

/-- Only the terminal group is restricted. Repeated indices are allowed. -/
def TerminalPrice (n : ℕ) (A : Type u) [Group A] : Prop :=
  ∀ {I : Type v} [Fintype I] (H : I → Subgroup A) (g : I → A),
    IsPartition H g → (∀ i, H i ≠ ⊤) → cost n (indices H univ) ≤ rate n

variable {G : Type u} [Group G] [Finite G] {n p : ℕ}

theorem kernel_price (hn : 0 < n) (hdiv : Nat.card G ∣ n) (h30 : 30^8 ∣ n)
    (hc : n.primeFactors.card ≤ 5) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    TerminalPrice.{u,v} n (primeKernel p G) := by
  intro I _ H g P ht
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
  obtain ⟨h20,h13⟩ := make_tail hn h30 hc
  by_cases h : p ∈ D
  · have hcov : cost n D ≤ cost n {p} := by
      apply cost_cover
      intro d he
      exact ⟨p,mem_singleton_self _,not_not.mp (hp.coprime_iff_not_dvd.not.mp (hc' p h d he))⟩
    rw [cost_one hn (hd p h)] at hcov
    have hu := inv_anti₀ (by norm_num : (0:ℚ)<7) (show (7:ℚ) ≤ p by exact_mod_cast hp7)
    change cost n D ≤ rate n
    linarith [h20.rate_floor]
  have hm (i : I) : p < (H i).index :=
    lt_of_le_of_ne (hl i) (fun e => h (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  have hs (i : I) (hi : (H i).index < 2*p) (q : ℕ) (hq : q.Prime)
      (hpq : p ≤ q) (hqi : q ≤ (H i).index) : q ≤ p :=
    hmax q (hq.mem_primeFactors ((near_interval hp (primeKernel_min hp)
      (primeKernel_action hp _ (ht i)) (hm i) hi hpq hqi).trans ha) hn.ne')
  by_cases hp' : p = 7
  · subst p
    have hsub : n.primeFactors ⊆ {2,3,5,7} := by
      intro q hq
      have hh : ∀ a ∈ range 8, Nat.Prime a → a ∈ ({2,3,5,7} : Finset ℕ) := by decide
      exact hh q (mem_range.mpr (Nat.lt_succ_of_le (hmax q hq))) (Nat.prime_of_mem_primeFactors hq)
    have W := h13 ((card_le_card hsub).trans (by decide))
    by_cases hlarge : ∀ d ∈ D, 13 ≤ d
    · exact W.bound hd hlarge hc'
    push Not at hlarge
    obtain ⟨d,hD,hlt⟩ := hlarge
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    have hi : (H i).index < 2*7 := by omega
    have hu := hs i hi 11 (by decide) (by decide)
    apply le_trans (P.small_action hp (primeKernel_min hp) (primeKernel_action hp _ (ht i))
      (hm i) hi hn ha (seven_prices (hm i) (by omega)))
    rcases W.bands with ⟨_,he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ <;> first | exact he | contradiction
  have hp11 : 11 ≤ p := by
    have hg : ∀ a ∈ Ico 7 11, Nat.Prime a → a = 7 := by decide
    exact le_of_not_gt fun h => hp' (hg p (mem_Ico.mpr ⟨hp7,h⟩) hp)
  by_cases hlarge : ∀ d ∈ D, 20 ≤ d
  · exact h20.bound hd hlarge hc'
  push Not at hlarge
  obtain ⟨d,hD,hlt⟩ := hlarge
  obtain ⟨i,_,rfl⟩ := mem_image.mp hD
  have hi : (H i).index < 2*p := by omega
  exact (P.small_action hp (primeKernel_min hp) (primeKernel_action hp _ (ht i))
    (hm i) hi hn ha (eleven_prices hp hp11 (hm i) hlt (hs i hi))).trans h20.rate_floor

end HerzogSchonheim
