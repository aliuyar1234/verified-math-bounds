module

public import HerzogSchonheim.PerfectBase
public import HerzogSchonheim.OddPrice
public import Mathlib.GroupTheory.Transfer

/-! # A necessary small action on the perfect subgroup -/

public section
namespace HerzogSchonheim
open Finset
universe u v
variable {G : Type u} [Group G] [Finite G] {K : Subgroup G}
variable {ι : Type v} [Fintype ι] {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.perfect_failure (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) [K.Normal] [Group.IsSolvable (G ⧸ K)]
    (hp : commutator K = ⊤) :
    2 ∣ Nat.card K ∧ ∃ U : Subgroup K, U.index ∈ ({6,8,9,10,12,14,15,16,18} : Finset ℕ) ∧
      ((Nat.card G).primeFactors.card ≤ 4 → U.index ≤ 12) ∧
      ∀ p, Largest p (Nat.card G) → ∃ A : Subgroup K, 5 ≤ A.index ∧ A.index ≤ U.index ∧
        ¬p ∣ A.normalCore.index := by
  let n := Nat.card G ^ 8
  have he : n.primeFactors = (Nat.card G).primeFactors := Nat.primeFactors_pow _ (by decide)
  have hd : Nat.card K ∣ n := K.card_subgroup_dvd_card.trans (dvd_pow_self _ (by decide : 8 ≠ 0))
  have hn' : 0 < n := pow_pos Nat.card_pos _
  obtain ⟨W,W'⟩ := make_tail hn' (pow_dvd_pow_of_dvd (P.contains_thirty hc hi hn) 8) (by rwa [he])
  have hf := P.price_failure hc hi hn (K := K)
  unfold TerminalPrice at hf
  push Not at hf
  obtain ⟨I,hI,V,b,R,ht,hb⟩ := hf
  let D := indices V univ
  have hd' (d : ℕ) (h : d ∈ D) : d ∣ Nat.card K := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (V i).index_dvd_card
  have hdn (d : ℕ) (h : d ∈ D) := (hd' d h).trans hd
  have hm (d : ℕ) (h : d ∈ D) : 5 ≤ d := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact min_five_of_perfect hp _ (ht i)
  have hpair (d : ℕ) (h : d ∈ D) (e : ℕ) (he : e ∈ D) : ¬d.Coprime e := by
    obtain ⟨_,_,hdv,_,hnc,_⟩ := R.linked (min_five_of_perfect hp) ht d h e he
    exact fun h => hnc (h.coprime_dvd_right hdv)
  change rate n < cost n D at hb
  have hall (d : ℕ) (h : d ∈ D) : ¬d.Prime := by
    intro hp'
    have hh : cost n D ≤ cost n {d} := by
      apply cost_cover
      intro e he
      exact ⟨d,mem_singleton_self _,not_not.mp (hp'.coprime_iff_not_dvd.not.mp (hpair d h e he))⟩
    rw [cost_one hn' (hdn d h)] at hh
    have hu := inv_anti₀ (by norm_num : (0:ℚ)<5) (show (5:ℚ) ≤ d by exact_mod_cast hm d h)
    linarith [W.rate_floor]
  constructor
  · by_contra ho
    exact hb.not_ge (odd_price W hdn hm (fun d h ht => ho (ht.trans (hd' d h))) hpair)
  have small : ∃ d ∈ D, d < 20 ∧ ((Nat.card G).primeFactors.card ≤ 4 → d < 13) := by
    by_cases h4 : (Nat.card G).primeFactors.card ≤ 4
    · by_contra! h
      exact hb.not_ge ((W' (by rwa [he])).bound hdn (fun d hd => by
        by_contra! ht
        have := (h d hd (by omega)).2
        omega) hpair)
    by_contra! h
    exact hb.not_ge (W.bound hdn (fun d hd => by
      by_contra! ht
      exact h4 (h d hd ht).1) hpair)
  obtain ⟨d,hD,h20,h12⟩ := small
  have test : ∀ a ∈ Ico 5 20, ¬ Nat.Prime a → a ∈ ({6,8,9,10,12,14,15,16,18} : Finset ℕ) := by decide
  have hu := test d (mem_Ico.mpr ⟨hm d hD,h20⟩) (hall d hD)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hD
  refine ⟨V i,hu,fun h => Nat.le_of_lt_succ (h12 h),?_⟩
  intro p hmax
  have hpr := Nat.prime_of_mem_primeFactors hmax.1
  have h7 := large_max (P.remaining hc hi hn).1 hmax
  by_contra! h
  have ha := h (V i) (min_five_of_perfect hp _ (ht i)) le_rfl
  have hle := hpr.dvd_factorial.mp (ha.trans (V i).index_normalCore_dvd_factorial_index)
  have hlt : p < (V i).index :=
    lt_of_le_of_ne hle fun e => hall _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (e ▸ hpr)
  have hmin (A : Subgroup K) (hA : A ≠ ⊤) : p ≤ A.index := by
    by_cases hle' : A.index ≤ (V i).index
    · exact hpr.dvd_factorial.mp ((h A (min_five_of_perfect hp _ hA) hle').trans
        A.index_normalCore_dvd_factorial_index)
    omega
  have hu' (h2 : (V i).index < 2*p) (q : ℕ) (hq : q.Prime)
      (hpq : p ≤ q) (hqi : q ≤ (V i).index) : q ≤ p :=
    hmax.2 q (hq.mem_primeFactors ((near_interval hpr hmin ha hlt h2 hpq hqi).trans
      K.card_subgroup_dvd_card) Nat.card_pos.ne')
  by_cases h7' : p = 7
  · subst p
    have hh : (Nat.card G).primeFactors ⊆ {2,3,5,7} := by
      intro q hq
      have hh : ∀ a ∈ range 8, Nat.Prime a → a ∈ ({2,3,5,7} : Finset ℕ) := by decide
      exact hh q (mem_range.mpr (Nat.lt_succ_of_le (hmax.2 q hq))) (Nat.prime_of_mem_primeFactors hq)
    have h4 := (card_le_card hh).trans (by decide : ({2,3,5,7} : Finset ℕ).card ≤ 4)
    have h2 : (V i).index < 2*7 := by have := h12 h4;omega
    have hh' := hu' h2 11 (by decide) (by decide)
    have hw := (W' (by rwa [he])).bands
    apply hb.not_ge
    apply le_trans (R.small_action hpr hmin ha hlt h2 hn' hd (seven_prices hlt (by omega)))
    rcases hw with ⟨_,hr,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ <;> first | exact hr | contradiction
  have hp11 : 11 ≤ p := by
    have hg : ∀ a ∈ Ico 7 11, Nat.Prime a → a = 7 := by decide
    exact le_of_not_gt fun h => h7' (hg p (mem_Ico.mpr ⟨h7,h⟩) hpr)
  have h2 : (V i).index < 2*p := by omega
  exact hb.not_ge ((R.small_action hpr hmin ha hlt h2 hn' hd
    (eleven_prices hpr hp11 hlt h20 (hu' h2))).trans W.rate_floor)

theorem perfect_odd_of_cyclic (h2 : 2 ∣ Nat.card G) (Q : Sylow 2 G) (hq : IsCyclic Q)
    (hp : commutator K = ⊤) : ¬2 ∣ Nat.card K := by
  have hm := (Nat.minFac_eq_two_iff _).mpr h2
  let f := MonoidHom.transferSylow Q (hq.normalizer_le_centralizer hm)
  have he : (Q : Subgroup G).index = Nat.card f.ker := (hq.isComplement' hm).index_eq_card
  have hk : K ≤ f.ker := by
    intro x hx
    have hu := perfect_ker hp (f.comp K.subtype)
    exact (show (⟨x,hx⟩ : K) ∈ (f.comp K.subtype).ker by rw [hu];trivial)
  exact fun h => Q.not_dvd_index (he.symm ▸ h.trans (Subgroup.card_dvd_of_le hk))

theorem cyclic_sylow_two_five (hn : (Nat.card G).primeFactors.card ≤ 5)
    (Q : Sylow 2 G) (hq : IsCyclic Q) (hc : 2 ≤ Fintype.card ι)
    (H : ι → Subgroup G) (g : ι → G) (P : IsPartition H g) : Repeated H := by
  refine repeated_iff.mpr fun hi => ?_
  obtain ⟨j,hj⟩ := perfect_base G
  have := derived_quotient (G := G) j
  exact perfect_odd_of_cyclic (dvd_trans (by decide) (P.contains_thirty hc hi hn)) Q hq hj
    (P.perfect_failure hc hi hn hj).1

theorem IsPartition.contains_sixty (P : IsPartition H g)
    (hc : 2 ≤ Fintype.card ι) (hi : Function.Injective fun i => (H i).index)
    (hn : (Nat.card G).primeFactors.card ≤ 5) : 60 ∣ Nat.card G := by
  have h4 : 4 ∣ Nat.card G := by
    by_contra h
    let Q : Sylow 2 G := Classical.arbitrary _
    have hq : IsCyclic Q := by
      apply isCyclic_of_card_dvd_prime (p := 2)
      obtain ⟨k,hk⟩ := Q.isPGroup'.exists_card_eq
      rw [hk]
      by_cases hl : 2 ≤ k
      · exact False.elim (h ((show 4 ∣ Nat.card Q by rw [hk];exact pow_dvd_pow 2 hl).trans
          Q.card_subgroup_dvd_card))
      exact (pow_dvd_pow 2 (show k ≤ 1 by omega)).trans (by decide)
    exact repeated_iff.mp (cyclic_sylow_two_five hn Q hq hc H g P) hi
  exact (by decide : Nat.Coprime 4 15).mul_dvd_of_dvd_of_dvd h4
    (dvd_trans (by decide) (P.contains_thirty hc hi hn))

end HerzogSchonheim
