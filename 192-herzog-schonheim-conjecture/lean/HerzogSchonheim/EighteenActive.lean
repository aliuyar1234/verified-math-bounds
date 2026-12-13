module

public import HerzogSchonheim.EighteenDegrees
import all HerzogSchonheim.EighteenDegrees
import all HerzogSchonheim.RankThree

/-! # No eighteen-point action supported on two, three and five -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Exponents
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

theorem eighteen_active (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 18) : ¬Smooth235 A.normalCore.index := by
  intro hs
  have hn : A ≠ ⊤ := by intro h;rw [h,index_top] at ha;omega
  have h7 : ¬7 ∣ A.normalCore.index := fun h => by have := hs 7 (by decide) h;omega
  have h5 : 5 ∣ A.normalCore.index := by
    by_contra hn5
    have hd := A.index_normalCore_dvd_factorial_index
    rw [ha] at hd
    have hq (q : ℕ) (hq : q.Prime) (hl : 5 ≤ q) : Nat.Coprime q A.normalCore.index :=
      hq.coprime_iff_not_dvd.mpr fun h => hn5 ((show q = 5 by have := hs _ hq h;omega) ▸ h)
    have hc : Nat.Coprime A.normalCore.index (5^3*7^2*11*13*17) :=
      (((((hq 5 (by decide) (by decide)).pow_left 3).mul_left
        ((hq 7 (by decide) (by decide)).pow_left 2)).mul_left
        (hq 11 (by decide) (by decide))).mul_left (hq 13 (by decide) (by decide))
        |>.mul_left (hq 17 (by decide) (by decide))).symm
    exact no_small_solvable hG hn (a := 16) (b := 8) (hc.dvd_of_dvd_mul_left hd)
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = 18 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpr : IsPreprimitive G X := by
    rw [← isCoatom_stabilizer_iff_preprimitive G x,he]
    refine ⟨hn,fun C h => by_contradiction fun hu => ?_⟩
    have hh := index_strictAnti h
    have hd := index_dvd_of_le h.le
    rw [ha] at hd
    have hc : C.index = 9 := (by decide : ∀ k ∈ Finset.Ico 7 18, k ∣ 18 → k = 9) _
      (Finset.mem_Ico.mpr ⟨hG _ hu,by omega⟩) hd
    exact h7 ((nine_active hG hc).trans (index_dvd_of_le (normalCore_mono h.le)))
  apply eighteen_degrees (G := G) x hx
  intro y hy
  let L := stabilizer G x
  let U := stabilizer L y
  have hh : A.normalCore.subgroupOf L ≤ U := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    have hk : g.val ∈ A.normalCore := hg
    rw [A.normalCore_eq_ker] at hk
    exact Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y
  have hf : U.normalCore.index ∣ A.normalCore.index :=
    (index_dvd_of_le (normal_le_normalCore.mpr hh)).trans (relIndex_dvd_index_of_normal _ _)
  have hd := (index_dvd_of_le U.normalCore_le).trans hf
  have hu : 5 ∣ U.normalCore.index := subdegree_prime (by decide) hy
    (by rw [he,ha];decide) (by rwa [he])
  have hl := (by decide : Nat.Prime 5).dvd_factorial.mp (hu.trans U.index_normalCore_dvd_factorial_index)
  have ho : U.index = (orbit L y).ncard := index_stabilizer _ _
  have ht := Set.ncard_le_card (insert x (orbit L y))
  rw [Set.ncard_insert_of_notMem (outside hy),hx] at ht
  change (orbit L y).ncard + 1 ≤ 18 at ht
  have hq (q : ℕ) (hq : q.Prime) (hl : 7 ≤ q) : ¬q ∣ U.index :=
    fun h => by have := hs _ hq (h.trans hd);omega
  have h89 : U.index ≠ 8 ∧ U.index ≠ 9 := by
    by_contra! h
    exact h7 ((active_image_interval (by decide : Nat.Prime 5) hu (by omega) (by omega)
      (by decide : 5 ≤ 7) (by omega)).trans hf)
  have := hq 7 (by decide) (by decide)
  have := hq 11 (by decide) (by decide)
  have := hq 13 (by decide) (by decide)
  have := hq 17 (by decide) (by decide)
  change (orbit L y).ncard ∈ _
  simp
  omega

end HerzogSchonheim
