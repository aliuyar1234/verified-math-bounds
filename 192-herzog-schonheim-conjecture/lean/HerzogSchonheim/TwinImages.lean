module

public import HerzogSchonheim.TwinTen
import all HerzogSchonheim.NearPrices
import Mathlib.Tactic.NormNum

/-! # The short actions involving one of the larger primes -/

public section
namespace HerzogSchonheim.Exponents.Twin
open Finset Subgroup MulAction
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n a b : ℕ}

private theorem short_prices {p m : ℕ} (hp : p.Prime) (hp' : 11 ≤ p)
    (h : p < m) (h' : m < 22) (hmax : ∀ q : ℕ, q.Prime → p ≤ q → q ≤ m → q ≤ p) :
    Certificate p m (24/143) := by
  have hs : ∀ a ∈ Ico 11 22, Nat.Prime a → a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 := by decide
  have he := hs p (mem_Ico.mpr ⟨hp',by omega⟩) hp
  have h13 := hmax 13 (by decide)
  have h17 := hmax 17 (by decide)
  have h19 := hmax 19 (by decide)
  have hu : (p = 11 ∧ m = 12) ∨ (p = 13 ∧ m = 14) ∨ (p = 13 ∧ m = 15) ∨
      (p = 13 ∧ m = 16) ∨ (p = 17 ∧ m = 18) ∨ (p = 19 ∧ m = 20) ∨
      (p = 19 ∧ m = 21) := by omega
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨{12,22,33},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{14,26,91},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{15,39,65},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{16,120,26},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{18,34,51},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  · exact ⟨{20,38,95},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩
  exact ⟨{21,57,133},by unfold Matches; decide,by norm_num [Finset.sum_insert]⟩

private theorem twelve_no_five (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {A : Subgroup G} (hi : A.index = 12) (hs : Smooth235 A.normalCore.index) :
    ¬5 ∣ A.normalCore.index := by
  intro ha
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = 12 := hi
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at hi;omega
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpr : IsPreprimitive G X := primitive_of_min (by decide : Nat.Prime 7) hG hn (by omega)
  have ht := two_of_subdegrees (x := x) (by decide : Nat.Prime 5)
    (by rw [he,hi];decide) (by rwa [he]) (.inl ⟨hx,rfl⟩)
  obtain ⟨s,_,hs'⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 2 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ];omega)
  have hl : A.normalCore ≤ fixingSubgroup G s := by
    rw [A.normalCore_eq_ker]
    intro k hk
    exact (mem_fixingSubgroup_iff G).mpr fun y _ => Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y
  have hh := ht.index_of_fixingSubgroup_mul hs'
  rw [hx] at hh
  norm_num [Nat.factorial] at hh
  have he' : 11 ∣ (fixingSubgroup G s).index := by omega
  have := hs 11 (by decide) (he'.trans (index_dvd_of_le hl))
  omega

variable (W : Twin n a b (indices H univ))
include W

theorem short (P : IsPartition H g) (hdiv : Nat.card G ∣ n)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {i : ι} (hi : H i ≠ ⊤) (hm : ∀ d ∈ indices H univ, (H i).index ≤ d)
    (hl : 12 ≤ (H i).index) (hu : (H i).index < 22) (hpr : ¬(H i).index.Prime) :
    density (theta n) (indices H univ) id ≤ 24/143 := by
  let K := (H i).normalCore
  have hk : K.index ∣ n := K.index_dvd_card.trans hdiv
  by_cases hs : Smooth235 K.index
  swap
  · obtain ⟨p,hp,hpl,ha,hmax⟩ : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ∣ K.index ∧
        ∀ q : ℕ, q.Prime → q ∣ K.index → q ≤ p := by
      have := W.lt
      have := W.lo
      by_cases hb : b ∣ K.index
      · refine ⟨b,W.pb,by omega,hb,?_⟩
        intro q hq h
        have := W.primes hq (h.trans hk)
        omega
      refine ⟨a,W.pa,W.lo,by_contradiction fun h => hs (W.smooth hk h hb),?_⟩
      intro q hq h
      have := W.primes hq (h.trans hk)
      have : q ≠ b := fun e => hb (e ▸ h)
      omega
    have hh := hp.dvd_factorial.mp (ha.trans (H i).index_normalCore_dvd_factorial_index)
    have hlt : p < (H i).index := lt_of_le_of_ne hh (fun e => hpr (e ▸ hp))
    have ht : (H i).index < 2*p := by omega
    exact W.theta_ordinary.trans (P.active_price hp ha hlt ht W.pos hdiv
      (short_prices hp hpl hlt hu fun q hq h1 h2 =>
        hmax q hq (active_image_interval hp ha hlt ht h1 h2)))
  have he (d : ℕ) (h : d ∈ indices H univ) : ∃ k ∈ highList, k ∣ d ∧ k ∣ K.index := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    let B := H j ⊔ K
    have hB : B ≠ ⊤ := by
      by_cases hij : i = j
      · subst j
        simpa only [B,K,sup_of_le_left (H i).normalCore_le] using hi
      have hh := project_disjoint (P.disjoint hij)
      intro ht
      exact Set.disjoint_left.mp hh (mem_own H g i)
        (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
    have hd : B.index ∣ K.index := index_dvd_of_le le_sup_right
    have hl : 8 ≤ B.index := by
      have := hG _ hB
      have hh : B.index ≠ 7 := fun e => W.no_seven (e ▸ hd.trans hk)
      omega
    have hsm : Smooth235 B.index := fun q hq h => hs q hq (h.trans hd)
    obtain ⟨k,hk,h⟩ := hsm.high hl
    exact ⟨k,hk,h.trans (index_dvd_of_le le_sup_left),h.trans hd⟩
  by_cases h : (H i).index = 12
  · have h5 : ¬5 ∣ K.index := twelve_no_five hG h hs
    apply W.twelve_price (fun d hd => hl.trans (hm d hd))
    intro d hd
    obtain ⟨k,hk,hkd,hk'⟩ := he d hd
    have h5' : ¬5 ∣ k := fun h => h5 (h.trans hk')
    exact ⟨k,(by decide : ∀ k ∈ highList, ¬5 ∣ k → k ∈ [8,9,12]) _ hk h5',hkd⟩
  have hl' : 15 ≤ (H i).index := by
    have hh : (H i).index ≠ 13 := by intro h;rw [h] at hpr;exact hpr (by decide)
    have hn : (H i).index ≠ 14 := fun e => W.no_seven ((show 7 ∣ (H i).index by rw [e];decide).trans
      ((H i).index_dvd_card.trans hdiv))
    omega
  apply W.small_price (fun d hd => hl'.trans (hm d hd))
  intro d hd
  obtain ⟨k,hk,hkd,_⟩ := he d hd
  exact ⟨k,hk,hkd⟩

end HerzogSchonheim.Exponents.Twin
