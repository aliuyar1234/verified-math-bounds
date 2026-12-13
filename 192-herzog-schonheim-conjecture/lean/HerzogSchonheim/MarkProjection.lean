module

public import HerzogSchonheim.FourteenImage

/-! # Projecting marks without classifying the eight-point image -/

@[expose] public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

def HasSevenFactor (A : Subgroup G) : Prop :=
  ∃ U : Subgroup G, A.normalCore ≤ U ∧ U.index = 7 ∧ ¬5 ∣ U.normalCore.index

theorem HasSevenFactor.mark (hf : HasSevenFactor A)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hn : ¬49 ∣ A.normalCore.index) (hd : 7 ∣ (B ⊔ A.normalCore).index) : Mark B := by
  obtain ⟨U,hu,h7,h5⟩ := hf
  have hk := normal_le_normalCore.mpr hu
  have hn' : ¬7 ∣ A.normalCore.relIndex U.normalCore := by
    intro h
    have hh := Nat.mul_dvd_mul h (show 7 ∣ U.normalCore.index from
      h7 ▸ index_dvd_of_le U.normalCore_le)
    rw [relIndex_mul_index hk] at hh
    exact hn hh
  have he := normal_index_split (B ⊔ A.normalCore) U.normalCore
  rw [sup_assoc,sup_of_le_right hk] at he
  rw [← he] at hd
  refine Mark.of_image hG h7 h5 (((by decide : Nat.Prime 7).dvd_mul.mp hd).resolve_left ?_)
  exact fun h => hn' (h.trans (relIndex_dvd_of_le_left _ le_sup_right))

theorem mark_small_projection (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 7 ∨ A.index = 14) (h11 : ¬11 ∣ A.normalCore.index) (hn : ¬Mark A)
    (hb : Mark B) {t : ℕ} (ht : B.index = 7*t) : (B ⊔ A.normalCore).index ∣ t := by
  refine (hb.factor_or_divides ht).resolve_left fun h => hn (HasSevenFactor.mark h hG ?_ ?_)
  · intro hd
    rcases ha with ha | ha
    · have he := A.index_normalCore_dvd_factorial_index
      rw [ha] at he
      exact (by decide : ¬49 ∣ Nat.factorial 7) (hd.trans he)
    exact h11 (fourteen_image hG ha hd)
  rw [sup_of_le_left A.normalCore_le]
  omega

theorem marked_eight (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (hf : HasSevenFactor A) (hn : ¬Mark B)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : 8 ∣ B.index := by
  have hh : ¬7 ∣ (B ⊔ A.normalCore).index := by
    have he := A.index_normalCore_dvd_factorial_index
    rw [ha] at he
    exact fun h => hn (hf.mark hG (fun h => (by decide : ¬49 ∣ Nat.factorial 8) (h.trans he)) h)
  have he := eight_partner ha (eight_active hG ha) (project_disjoint hd)
  exact (he.resolve_right fun h => hh ((by decide : 7 ∣ 14).trans h)).trans
    (index_dvd_of_le le_sup_left)

theorem plain_eight (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (hf : ¬HasSevenFactor A)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    let d := (B ⊔ A.normalCore).index
    8 ∣ d ∨ 28 ∣ d ∨ 42 ∣ d ∨ 70 ∣ d := by
  let D := B ⊔ A.normalCore
  let d := D.index
  have hm := A.index_normalCore_dvd_factorial_index
  rw [ha] at hm
  have hh : d ∣ Nat.factorial 8 := (index_dvd_of_le (show A.normalCore ≤ D from le_sup_right)).trans hm
  have hd' := project_disjoint hd
  have he : 8 ∣ d ∨ 14 ∣ d := eight_partner ha (eight_active hG ha) hd'
  have hn : d ≠ 14 := by
    intro e
    obtain ⟨U,hu,h7,h5⟩ := Mark.of_disjoint hG ha e hd'
    exact hf ⟨U,le_sup_right.trans hu,h7,h5⟩
  rcases he with he | ⟨t,ht⟩
  · exact .inl he
  have ht' : t ∣ 2880 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 14)).mp
    (show 14*t ∣ 14*2880 from ht ▸ hh)
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have hu : q = 2 ∨ q = 3 ∨ q = 5 := by
    rcases hq.dvd_mul.mp (show q ∣ (2^6*3^2)*5 from hqt.trans ht') with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)))
    exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
  change 8 ∣ d ∨ 28 ∣ d ∨ 42 ∣ d ∨ 70 ∣ d
  rcases hu with rfl | rfl | rfl <;> omega

end HerzogSchonheim
