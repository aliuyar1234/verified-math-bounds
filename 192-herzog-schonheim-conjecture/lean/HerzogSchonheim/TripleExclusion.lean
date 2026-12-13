module

public import HerzogSchonheim.CentralThree
public import HerzogSchonheim.SevenFull
public import HerzogSchonheim.TwentyFour

/-! # The incompatible pair of indices twenty-four and thirty -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G} {a b : G}

theorem triples_thirty (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 24) (hb : B.index = 30)
    (hl : A ≤ C) (hc : C.index = 8)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  let N := C.normalCore
  by_cases hk : N ≤ A
  · have hh := triple_no_five hG ha hc hl hk
    have hu := project_disjoint hd
    have hn : B ⊔ A.normalCore ≠ ⊤ := by
      intro he
      exact Set.disjoint_left.mp hu (show a ∈ a • (A : Set G) from ⟨1,A.one_mem,mul_one _⟩)
        (by rw [he,mem_leftCoset_iff];trivial)
    let L := B ⊔ A.normalCore
    have h5 : ¬5 ∣ L.index := fun h =>
      hh (h.trans (index_dvd_of_le ((normal_le_normalCore.mpr hk).trans le_sup_right)))
    have hd' : L.index ∣ 30 := hb ▸ index_dvd_of_le le_sup_left
    have he : L.index ∣ 6 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm.dvd_of_dvd_mul_left hd'
    have hl' : 7 ≤ L.index := hG _ hn
    have := Nat.le_of_dvd (by decide : 0 < 6) he
    omega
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
    rw [hb] at h
    exact (Nat.le_of_dvd (by decide) h).trans_lt (by decide)
  have hn : ¬3*3 ∣ B.relIndex N := by
    intro h
    have := h.trans (dvd_of_mul_right_eq _ (normal_index_split B N))
    rw [hb] at this
    contradiction
  have hh : ¬Disjoint (a • (C : Set G)) (b • (B : Set G)) := by
    intro h
    have := eight_partner hc (eight_active hG hc) h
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

theorem twenty_four_thirty (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h11 : ¬11 ∣ Nat.card G) (h23 : ¬23 ∣ Nat.card G)
    (ha : A.index = 24) (h7 : 7 ∣ A.normalCore.index) (hb : B.index = 30)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  obtain ⟨C,hl,hc⟩ := twenty_four_blocks hG h11 h23 ha h7
  exact triples_thirty hG ha hb hl hc hd

end HerzogSchonheim
