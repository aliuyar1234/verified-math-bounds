module

public import HerzogSchonheim.ThetaLayers
public import HerzogSchonheim.EightNine
public import HerzogSchonheim.TenAction
public import HerzogSchonheim.FourKernel
public import HerzogSchonheim.MoveFive
import all HerzogSchonheim.FourKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The entire local estimate for four primes with largest prime at least eleven -/

public section
namespace HerzogSchonheim
open Finset Exponents
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {p n : ℕ}

omit [Finite G] in
private theorem smooth_projection (P : IsPartition H g)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hne : ¬7 ∣ Nat.card G) (hs : ∀ d, d ∣ Nat.card G → ¬p ∣ d → Smooth235 d)
    {i : ι} (hi : H i ≠ ⊤) (hp : ¬p ∣ (H i).normalCore.index) :
    ∀ d ∈ indices H univ, ∃ k, 8 ≤ k ∧ k ∣ d ∧ Smooth235 k := by
  intro d h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  let B := H j ⊔ (H i).normalCore
  have hB : B ≠ ⊤ := by
    by_cases hij : i = j
    · subst j
      rwa [show B = H i from sup_of_le_left (H i).normalCore_le]
    have he := project_disjoint (P.disjoint hij)
    intro ht
    exact Set.disjoint_left.mp he (mem_own H g i)
      (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
  have hk : B.index ∣ (H i).normalCore.index := Subgroup.index_dvd_of_le le_sup_right
  have h7 : B.index ≠ 7 := fun e => hne (e ▸ B.index_dvd_card)
  exact ⟨B.index,by have := hG B hB;omega,Subgroup.index_dvd_of_le le_sup_left,
    hs _ B.index_dvd_card (fun h => hp (h.trans hk))⟩

theorem residual_price (hn : 0 < n) (hdiv : Nat.card G ∣ n) (h30 : 30^8 ∣ n)
    (hc : n.primeFactors.card ≤ 4) (hp : p.Prime) (hp11 : 11 ≤ p) (hpn : p ∣ n)
    (h7 : ¬7 ∣ n) (hs : ∀ d, d ∣ n → ¬p ∣ d → Smooth235 d)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤) :
    density (theta n) (indices H univ) id ≤ 3/4 * rate n := by
  let D := indices H univ
  have hd (d : ℕ) (h : d ∈ D) : d ∣ n := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (H i).index_dvd_card.trans hdiv
  have hm (d : ℕ) (h : d ∈ D) : 7 ≤ d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hG _ (ht i)
  have hpair (d : ℕ) (h : d ∈ D) (e : ℕ) (he : e ∈ D) : ¬d.Coprime e := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    by_cases hij : i = j
    · subst j
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (hG _ (ht i)))
        dvd_rfl dvd_rfl
    exact P.not_coprime hij
  have W := (make_tail hn h30 (by omega)).1
  have hr := (four_rates W hc h7).1
  have ht' : 2/11 ≤ 3/4 * rate n := by linarith
  have hu := theta_le_cost (d := id) (S := D) hn ((by decide : 10 ∣ 30^8).trans h30) hd
  rw [image_id] at hu
  by_cases h : ∃ q ∈ D, Nat.Prime q
  · obtain ⟨q,hq,hpr⟩ := h
    have hh : cost n D ≤ cost n {q} := cost_cover n fun d h =>
      ⟨q,mem_singleton_self _,not_not.mp (hpr.coprime_iff_not_dvd.not.mp (hpair q hq d h))⟩
    rw [cost_one hn (hd q hq)] at hh
    have hl := inv_anti₀ (by norm_num : (0:ℚ)<7) (show (7:ℚ) ≤ q by exact_mod_cast hm _ hq)
    exact hu.trans (hh.trans (hl.trans (by linarith)))
  push Not at h
  by_cases hl : ∀ d ∈ D, 12 ≤ d
  swap
  · push Not at hl
    obtain ⟨d,hD,hlt⟩ := hl
    have test : ∀ m ∈ Ico 7 12, ¬Nat.Prime m → m = 10 ∨ m = 8 ∨ m = 9 := by decide
    have he := test d (mem_Ico.mpr ⟨hm _ hD,hlt⟩) (h _ hD)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    rcases he with he | he
    · exact hu.trans (P.ten_action ht hG he hn hdiv h30 h7 hr)
    exact hu.trans ((P.eight_nine hG he hn hdiv h30 h7).trans (by linarith))
  by_cases hh : ∀ d ∈ D, 20 ≤ d
  · exact hu.trans (four_tail W hc h7 hd hh hpair)
  push Not at hh
  obtain ⟨m,hm',hlt⟩ := hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm'
  by_cases ha : p ∣ (H i).normalCore.index
  · have hle := hp.dvd_factorial.mp (ha.trans (H i).index_normalCore_dvd_factorial_index)
    have hlt' : p < (H i).index := lt_of_le_of_ne hle fun e => h _ hm' (e ▸ hp)
    have h2 : (H i).index < 2*p := by omega
    have hh (q : ℕ) (hq : q.Prime) (hq' : p ≤ q) (hqi : q ≤ (H i).index) :=
      hmax q (hq.mem_primeFactors ((active_interval hp ha hlt' h2 hq' hqi).trans hdiv) hn.ne')
    exact hu.trans ((P.active_price hp ha hlt' h2 hn hdiv (sharper_prices hp hp11 hlt' hlt hh)).trans ht')
  exact (layer_price hn h30 hp hp11 hpn hd hl hpair (fun d h => hs d (hd d h))
    (smooth_projection P hG (fun h => h7 (h.trans hdiv)) (fun d h => hs d (h.trans hdiv))
      (ht i) ha)).trans ht'

end HerzogSchonheim
