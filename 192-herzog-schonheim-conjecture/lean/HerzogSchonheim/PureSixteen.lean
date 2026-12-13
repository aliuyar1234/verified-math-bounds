module

public import HerzogSchonheim.InnerActive
import all HerzogSchonheim.RankThree

/-! # The factor five in every subdegree of a sixteen-point action without larger primes -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Exponents
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

theorem sixteen_suborbit (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 16) (hs : Smooth235 A.normalCore.index)
    {x y : G ⧸ A} (hy : x ≠ y) : 5 ∣ (orbit (stabilizer G x) y).ncard := by
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have h7 : ¬7 ∣ A.normalCore.index := fun h => by have := hs 7 (by decide) h;omega
  have h5 : 5 ∣ A.normalCore.index := by
    by_contra hn5
    have hd := A.index_normalCore_dvd_factorial_index
    rw [ha] at hd
    have hq (q : ℕ) (hq : q.Prime) (hl : 5 ≤ q) : Nat.Coprime q A.normalCore.index :=
      hq.coprime_iff_not_dvd.mpr fun h => hn5 ((show q = 5 by have := hs _ hq h;omega) ▸ h)
    have hc : Nat.Coprime A.normalCore.index (5^3*7^2*11*13) :=
      (((((hq 5 (by decide) (by decide)).pow_left 3).mul_left
        ((hq 7 (by decide) (by decide)).pow_left 2)).mul_left
        (hq 11 (by decide) (by decide))).mul_left (hq 13 (by decide) (by decide))).symm
    exact no_small_solvable hG hn (a := 15) (b := 6) (hc.dvd_of_dvd_mul_left hd)
  let X := G ⧸ A
  have hx : Nat.card X = 16 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpr : IsPreprimitive G X := by
    rw [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),stabilizer_quotient]
    refine ⟨hn,fun C h => by_contradiction fun hu => ?_⟩
    have hh := index_strictAnti h
    have hd := index_dvd_of_le h.le
    rw [ha] at hd
    have hc : C.index = 8 := (by decide : ∀ k ∈ Finset.Ico 7 16, k ∣ 16 → k = 8) _
      (Finset.mem_Ico.mpr ⟨hG _ hu,by omega⟩) hd
    exact h7 ((eight_active hG hc).trans (index_dvd_of_le (normalCore_mono h.le)))
  let L := stabilizer G x
  let s := orbit L y
  let F (d : ℕ) := d = 0 ∨ d = 5 ∨ d = 6 ∨ 10 ≤ d
  have hall (z : X) (hz : x ≠ z) : F (orbit L z).ncard ∧ (orbit L z).ncard ≠ 11 ∧
      (orbit L z).ncard ≠ 13 ∧ (orbit L z).ncard ≠ 14 := by
    let U := stabilizer L z
    have hh : A.normalCore.subgroupOf L ≤ U := by
      intro g hg
      apply mem_stabilizer_iff.mpr
      have hk : g.val ∈ A.normalCore := hg
      rw [A.normalCore_eq_ker] at hk
      exact Equiv.congr_fun (MonoidHom.mem_ker.mp hk) z
    have hf : U.normalCore.index ∣ A.normalCore.index :=
      (index_dvd_of_le (normal_le_normalCore.mpr hh)).trans (relIndex_dvd_index_of_normal _ _)
    have hd := (index_dvd_of_le U.normalCore_le).trans hf
    have hu : 5 ∣ U.normalCore.index := subdegree_prime (by decide) hz
      (by rw [index_stabilizer_of_transitive,hx];decide) (h5.trans (index_dvd_of_le (core_at_point x)))
    have hl := (by decide : Nat.Prime 5).dvd_factorial.mp (hu.trans U.index_normalCore_dvd_factorial_index)
    have ho : U.index = (orbit L z).ncard := index_stabilizer _ _
    have ht := Set.ncard_le_card (insert x (orbit L z))
    rw [Set.ncard_insert_of_notMem (outside hz),hx] at ht
    change (orbit L z).ncard + 1 ≤ 16 at ht
    have hq (q : ℕ) (hq : q.Prime) (hl : 7 ≤ q) : ¬q ∣ U.index :=
      fun h => by have := hs _ hq (h.trans hd);omega
    have h89 : U.index ≠ 8 ∧ U.index ≠ 9 := by
      by_contra! h
      exact h7 ((active_image_interval (by decide : Nat.Prime 5) hu (by omega) (by omega)
        (by decide : 5 ≤ 7) (by omega)).trans hf)
    have := hq 7 (by decide) (by decide)
    have := hq 11 (by decide) (by decide)
    have := hq 13 (by decide) (by decide)
    unfold F
    omega
  have hrem : F (15 - s.ncard) := by
    have hh : (insert x s)ᶜ.ncard = 15 - s.ncard := by
      rw [Set.ncard_compl,Set.ncard_insert_of_notMem (outside hy),hx]
      change 16 - (s.ncard+1) = _
      omega
    rw [← hh]
    apply orbit_closed (G := L) (S := F) (by left;rfl) (by unfold F;intros;omega)
    · intro z hz w hw h
      rcases h with rfl|hs
      · exact outside (G := G) (show w ≠ z from fun e => hz (.inl e.symm)) hw
      exact hz (.inr (mem_orbit_trans (mem_orbit_symm.mp hw) hs))
    intro z hz
    exact (hall z (fun e => hz (.inl e.symm))).1
  have hh := hall y hy
  have hl : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,mem_orbit_self _⟩
  have hu : s.ncard < 16 := (Set.ncard_lt_card (show s ≠ Set.univ from
    fun e => outside hy (by rw [show orbit (stabilizer G x) y = _ from e];trivial))).trans_eq hx
  change F s.ncard ∧ s.ncard ≠ 11 ∧ s.ncard ≠ 13 ∧ s.ncard ≠ 14 at hh
  change 5 ∣ s.ncard
  unfold F at hh hrem
  omega

end HerzogSchonheim
