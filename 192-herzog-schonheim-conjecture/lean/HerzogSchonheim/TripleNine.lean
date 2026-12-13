module

public import HerzogSchonheim.EighteenActive
import all HerzogSchonheim.TwentyFour
public import HerzogSchonheim.InnerFourteen
public import HerzogSchonheim.TripleExclusion

/-! # The triple section and the two prime omissions on the image -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

variable {A B : Subgroup G} {a b : G}

theorem twenty_four_quotient (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h11 : ¬11 ∣ A.normalCore.index) (h23 : ¬23 ∣ A.normalCore.index)
    (ha : A.index = 24) (h7 : 7 ∣ A.normalCore.index) :
    ∃ C : Subgroup G, A ≤ C ∧ C.index = 8 := by
  let X := G ⧸ A
  have hc : Nat.card X = 24 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hn : ¬IsCoatom A := by
    intro h
    have : IsPreprimitive G X := by
      rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ A),
        stabilizer_quotient]
    refine twenty_four_test (G := G) hc ?_
    intro x y he
    refine ⟨subdegree_min (by decide : Nat.Prime 7) he (by
      rw [index_stabilizer_of_transitive,hc];decide) (h7.trans (index_dvd_of_le (core_at_point x))),?_⟩
    rw [← index_stabilizer]
    intro h
    have hl : A.normalCore ≤ stabilizer G y ⊓ stabilizer G x := by
      rw [A.normalCore_eq_ker]
      intro k hk
      exact ⟨mem_stabilizer_iff.mpr (Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y),
        mem_stabilizer_iff.mpr (Equiv.congr_fun (MonoidHom.mem_ker.mp hk) x)⟩
    have hu := index_dvd_of_le hl
    rw [index_inf,relIndex,stabilizer_subgroupOf,h] at hu
    exact h23 ((dvd_mul_right _ _).trans hu)
  unfold IsCoatom at hn
  push Not at hn
  obtain ⟨C,hC,hne⟩ := hn (by intro h;rw [h,index_top] at ha;omega)
  have hl := hG _ hne
  have hu := index_strictAnti hC
  have hd := index_dvd_of_le hC.le
  rw [ha] at hd
  have hh : C.index ≠ 12 := fun h => h11 ((twelve_eleven hG h).trans (index_dvd_of_le (normalCore_mono hC.le)))
  exact ⟨C,hC.le,(by decide : ∀ i ∈ Ico 7 24, i ∣ 24 → i ≠ 12 → i = 8) _
    (mem_Ico.mpr (by omega)) hd hh⟩

theorem triples_psi (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 24) (hf : ¬HasSevenFactor C)
    (hl : A ≤ C) (hc : C.index = 8)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    8 ∣ B.index ∨ 28 ∣ B.index ∨ 70 ∣ B.index ∨ 9 ∣ B.index := by
  by_contra! h
  obtain ⟨h8,h28,h70,h9⟩ := h
  let N := C.normalCore
  by_cases hk : N ≤ A
  · have hh := triple_no_five hG ha hc hl hk
    exact hf (cube_factor hG hc hh)
  have he : A ⊔ N = C := by
    have hsub : A ⊔ N ≤ C := sup_le hl C.normalCore_le
    by_contra ht
    have hi := index_strictAnti (lt_of_le_of_ne hsub ht)
    have hu := index_strictAnti (lt_of_le_not_ge le_sup_left
      (fun h => hk (le_sup_right.trans h)))
    have hh := index_dvd_of_le (le_sup_left : A ≤ A ⊔ N)
    have hd' := index_dvd_of_le hsub
    rw [ha] at hh
    rw [hc] at hd'
    exact (by decide : ∀ k ∈ Finset.Ioo 8 24, k ∣ 24 → 8 ∣ k → False) _
      (Finset.mem_Ioo.mpr (by omega)) hh hd'
  have ht : A.relIndex N = 3 := by
    have := normal_index_split A N
    rw [he,hc,ha] at this
    omega
  have hg : Nat.gcd (A ⊔ N).index (B ⊔ N).index < 7 := by
    rw [he,hc]
    have h := Nat.dvd_gcd (Nat.gcd_dvd_left 8 (B ⊔ N).index)
      ((Nat.gcd_dvd_right _ _).trans (index_dvd_of_le (le_sup_left : B ≤ B ⊔ N)))
    exact (by decide : ∀ a ∈ Finset.Icc 1 8, a ∣ 8 → a ≠ 8 → a < 7)
      _ (Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by decide),
        Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)⟩) (Nat.gcd_dvd_left _ _)
      (fun he => h8 (he ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (index_dvd_of_le (le_sup_left : B ≤ B ⊔ N))))
  have hn : ¬3*3 ∣ B.relIndex N := fun h => h9 (h.trans (dvd_of_mul_right_eq _ (normal_index_split B N)))
  have hh : ¬Disjoint (a • (C : Set G)) (b • (B : Set G)) := by
    intro h
    have := full_eight_partner hG hc hf h
    omega
  obtain ⟨w,hw,hw'⟩ := Set.not_disjoint_iff.mp hh
  let H : Bool → Subgroup G := fun i => if i then A else B
  let g : Bool → G := fun i => if i then a else b
  have hA : Touch H g N w true := by
    rw [touch_iff]
    change a⁻¹*w ∈ A ⊔ N
    rw [he]
    exact (mem_leftCoset_iff _).mp hw
  obtain ⟨x,hx⟩ := hA
  have hy : w * (1:N).val ∈ g false • (H false : Set G) := by simpa [g,H] using hw'
  have hdis : Disjoint (x • (A.subgroupOf N : Set N)) ((1:N) • (B.subgroupOf N : Set N)) := by
    exact Set.disjoint_left.mpr fun y h1 h2 => Set.disjoint_left.mp hd
      ((slice_mem N w hx y).mp h1) ((slice_mem N w hy y).mp h2)
  exact no_three_section (A := A) (N := N) hG ha (by rw [he,hc])
    (invariant_section (A := A) (B := B) hG Nat.prime_three ht hg hdis hn)

end HerzogSchonheim
