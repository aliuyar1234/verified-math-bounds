module

public import HerzogSchonheim.NearDegree
public import HerzogSchonheim.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Exact small-degree price certificates -/

public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise

theorem cost_bound_sum {n : ℕ} (hn : 0 < n) {D E : Finset ℕ}
    (hd : ∀ d ∈ D, d ∣ n) (h : ∀ d ∈ D, ∃ e ∈ E, e ∣ d) :
    cost n D ≤ ∑ e ∈ E, (e:ℚ)⁻¹ := by
  let F := E.filter (· ∣ n)
  have hc : cost n D ≤ cost n F := by
    refine cost_cover _ fun d he => ?_
    obtain ⟨e,he',hed⟩ := h d he
    exact ⟨e,mem_filter.mpr ⟨he',hed.trans (hd d he)⟩,hed⟩
  have aux (S : Finset ℕ) (hs : ∀ e ∈ S, e ∣ n) :
      cost n S ≤ ∑ e ∈ S, (e:ℚ)⁻¹ := by
    induction S using Finset.induction_on with
    | empty => simp [cost,hits]
    | @insert a S ha ih =>
      rw [sum_insert ha,← singleton_union]
      apply (cost_union n _ _).trans
      rw [cost_one hn (hs a (mem_insert_self _ _))]
      exact add_le_add le_rfl (ih fun d h => hs d (mem_insert_of_mem h))
  exact hc.trans ((aux F fun e h => (mem_filter.mp h).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))

def Matches (p m : ℕ) (E : Finset ℕ) : Prop :=
  (∀ j ∈ Finset.Icc 1 (m-p), ∃ e ∈ E, e ∣ m.choose j) ∧
  (∀ q ∈ Finset.Icc 2 m, q.Prime → q ∣ m → ∃ e ∈ E, e ∣ p*q)

def Certificate (p m : ℕ) (r : ℚ) : Prop :=
  ∃ E : Finset ℕ, Matches p m E ∧ (∑ e ∈ E, (e:ℚ)⁻¹) ≤ r

theorem seven_prices {m : ℕ} (h : 7 < m) (h' : m < 11) : Certificate 7 m (8/35) := by
  have he : m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases he with rfl | rfl | rfl
  · exact ⟨{8,14},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{9,21},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{10,45,14,35},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩

theorem eleven_prices {p m : ℕ} (hp : p.Prime) (hp' : 11 ≤ p)
    (h : p < m) (h' : m < 20) (hmax : ∀ q : ℕ, q.Prime → p ≤ q → q ≤ m → q ≤ p) :
    Certificate p m (16/77) := by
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

variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι] {p : ℕ}

theorem IsPartition.active_price {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g)
    (hp : p.Prime)
    {i : ι} (ha : p ∣ (H i).normalCore.index)
    (hl : p < (H i).index) (hm : (H i).index < 2*p)
    {n : ℕ} (hn : 0 < n) (hdiv : Nat.card G ∣ n) {r : ℚ}
    (hcert : Certificate p (H i).index r) : cost n (indices H univ) ≤ r := by
  obtain ⟨E,⟨hc₁,hc₂⟩,he⟩ := hcert
  refine le_trans (cost_bound_sum hn ?_ ?_) he
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact (H j).index_dvd_card.trans hdiv
  intro d hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  by_cases hij : i = j
  · subst j
    simpa using hc₁ 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  by_cases hb : p ∣ (H j).index
  · obtain ⟨q,hq,hqi,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (P.not_coprime hij)
    have hne : p ≠ q := by
      intro eq
      subst q
      obtain ⟨k,hk⟩ := hqi
      have hk2 : 2 ≤ k := by
        by_contra! h
        have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
        rw [mul_one] at this
        omega
      exact hm.not_ge ((Nat.mul_le_mul hk2 le_rfl).trans_eq ((mul_comm k p).trans hk.symm))
    obtain ⟨e,he,hed⟩ := hc₂ q (mem_Icc.mpr
      ⟨hq.two_le,Nat.le_of_dvd (hp.pos.trans hl) hqi⟩) hq hqi
    exact ⟨e,he,hed.trans (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hb hqj)⟩
  obtain ⟨k,hk,hkd⟩ := active_partner hp ha hl hm (P.disjoint hij) hb
  obtain ⟨e,he,hek⟩ := hc₁ k hk
  exact ⟨e,he,hek.trans hkd⟩

theorem IsPartition.small_action {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g)
    (hp : p.Prime) (_hG : ∀ U : Subgroup G, U ≠ ⊤ → p ≤ U.index)
    {i : ι} (ha : p ∣ (H i).normalCore.index)
    (hl : p < (H i).index) (hm : (H i).index < 2*p)
    {n : ℕ} (hn : 0 < n) (hdiv : Nat.card G ∣ n) {r : ℚ}
    (hcert : Certificate p (H i).index r) : cost n (indices H univ) ≤ r :=
  P.active_price hp ha hl hm hn hdiv hcert

end HerzogSchonheim
