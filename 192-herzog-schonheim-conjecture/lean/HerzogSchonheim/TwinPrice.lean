module

public import HerzogSchonheim.TwinImages
import all HerzogSchonheim.TenPrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Local estimate for five primes in the absence of seven -/

public section
namespace HerzogSchonheim.Exponents.Twin
open Finset Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n a b : ℕ} (W : Twin n a b (indices H univ))
include W

theorem twenty_two (P : IsPartition H g) (hdiv : Nat.card G ∣ n)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {i : ι} (hi : (H i).index = 22) (hm : ∀ d ∈ indices H univ, 22 ≤ d) :
    density (theta n) (indices H univ) id ≤ 24/143 := by
  obtain ⟨C,hC,_,hc,h⟩ := double_partner (A := H i) (by decide : Nat.Prime 11)
    (by decide) (fun U h => lt_of_lt_of_le (by decide) (hG U h)) hi
  have hl : 12 ≤ C.index := by
    have := hG C hC
    unfold Nat.ModEq at hc
    omega
  let D := indices H univ
  let T := D.filter (fun d => 11 ∣ d)
  let U := D.filter (fun d => ¬11 ∣ d)
  have he : cost n D ≤ cost n T + cost n U := by
    refine le_trans (cost_mono n ?_) (cost_union n T U)
    intro d hd
    simp [T,U,hd,em]
  have h11 : 11 ∣ n := (show 11 ∣ (H i).index by rw [hi];decide).trans
    ((H i).index_dvd_card.trans hdiv)
  have ht := omit_atoms (D := T) W.pos (fun d h => W.div d (mem_filter.mp h).1)
    h11 (fun _ h => (mem_filter.mp h).2) {11} (by simp [h11]) (by
      intro i hi d h hv
      rw [mem_singleton.mp hi] at hv
      have := Nat.le_of_dvd (by decide) hv
      have := hm d (mem_filter.mp h).1
      omega)
  norm_num at ht
  have hu : cost n U ≤ cost n {C.index} := by
    refine cost_cover _ ?_
    intro d hd
    obtain ⟨hd,h11⟩ := mem_filter.mp hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    have hij : i ≠ j := by intro e;subst j;rw [hi] at h11;exact h11 (by decide)
    exact ⟨_,mem_singleton_self _,h _ _ _ (P.disjoint hij) h11⟩
  rw [cost_one W.pos (C.index_dvd_card.trans hdiv)] at hu
  have hh := inv_anti₀ (by norm_num : (0:ℚ)<12) (show (12:ℚ) ≤ C.index by exact_mod_cast hl)
  exact W.theta_ordinary.trans (he.trans (by linarith [W.rate_bound]))

theorem price (P : IsPartition H g) (hdiv : Nat.card G ∣ n)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index) (ht : ∀ i, H i ≠ ⊤) :
    density (theta n) (indices H univ) id ≤ 3/4 * rate n := by
  refine le_trans ?_ W.rate_bound
  obtain ⟨u,_⟩ := (P 1).exists
  obtain ⟨m,hmem,hm⟩ := exists_min_image (indices H univ) id
    ⟨(H u).index,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩
  simp only [id_eq] at hm
  by_cases h : 23 ≤ m
  · exact W.tail_price fun d hd => h.trans (hm d hd)
  have hdivm := W.div _ hmem
  have h7 : m ≠ 7 := fun e => W.no_seven (e ▸ hdivm)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
  have hl := hG _ (ht i)
  by_cases hp : (H i).index.Prime
  · have hh : cost n (indices H univ) ≤ cost n {(H i).index} := by
      refine cost_cover _ fun d hd => ⟨_,mem_singleton_self _,?_⟩
      exact not_not.mp (hp.coprime_iff_not_dvd.not.mp (W.pair _
        (mem_image.mpr ⟨i,mem_univ _,rfl⟩) d hd))
    rw [cost_one W.pos hdivm] at hh
    exact W.theta_ordinary.trans (hh.trans ((inv_anti₀ (by norm_num : (0:ℚ)<7)
      (by exact_mod_cast hl)).trans (by norm_num)))
  by_cases hi : (H i).index = 22
  · exact W.twenty_two P hdiv hG hi (hi ▸ hm)
  by_cases h12 : 12 ≤ (H i).index
  · exact W.short P hdiv hG (ht i) hm h12 (by omega) hp
  by_cases h10 : (H i).index = 10
  · exact W.ten hG hdiv P h10
  have h11 : (H i).index ≠ 11 := by intro e;rw [e] at hp;exact hp (by decide)
  exact W.theta_ordinary.trans ((P.eight_nine hG (i := i) (by omega) W.pos hdiv W.pad W.no_seven).trans
    (by norm_num))

end HerzogSchonheim.Exponents.Twin
