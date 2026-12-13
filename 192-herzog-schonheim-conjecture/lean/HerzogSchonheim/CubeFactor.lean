module

public import HerzogSchonheim.CubeOrbit
public import HerzogSchonheim.EightSeventy

/-! # Two alternatives for every transitive action on eight letters -/

public section
namespace HerzogSchonheim
open Subgroup Equiv Perm MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

theorem cube_factor (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (h5 : ¬5 ∣ A.normalCore.index) : HasSevenFactor A := by
  let e : (G ⧸ A) ≃ Cube.V := (Finite.equivFinOfCardEq ha).trans (Finite.equivFinOfCardEq Cube.points).symm
  let f := e.permCongrHom.toMonoidHom.comp (toPermHom G (G ⧸ A))
  let F : G →* alternatingGroup Cube.V := f.codRestrict _ (fun g => mem_alternatingGroup.mpr
    (even_image hG f g))
  have he : F.ker = A.normalCore := by
    rw [normalCore_eq_ker]
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
    change e.permCongrHom (toPermHom G (G ⧸ A) g) = 1 ↔ _
    rw [← map_one e.permCongrHom,e.permCongrHom.injective.eq_iff]
  obtain ⟨U,hu,h7⟩ := Cube.affine_factor hG F (by rwa [he]) (by rw [he];exact eight_active hG ha)
  rw [he] at hu
  exact ⟨U,hu,h7,fun h => h5 (h.trans (index_dvd_of_le (normal_le_normalCore.mpr hu)))⟩

theorem cube_iff (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) : HasSevenFactor A ↔ ¬5 ∣ A.normalCore.index :=
  ⟨HasSevenFactor.no_five hG ha,cube_factor hG ha⟩

theorem full_eight_partner (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (hf : ¬HasSevenFactor A)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    8 ∣ B.index ∨ 28 ∣ B.index ∨ 70 ∣ B.index := by
  by_cases h5 : 5 ∣ B.index
  · rcases eight_partner ha (eight_active hG ha) hd with h | h
    · exact .inl h
    exact .inr (.inr (by omega))
  have h := not_not.mp (mt (cube_factor hG ha) hf)
  obtain ⟨j,hj,hjd⟩ := active_partner (by decide : Nat.Prime 5) h (by omega) (by omega) hd h5
  rw [ha] at hj hjd
  have hh : ∀ k ∈ Finset.Icc 1 (8-5), 8 ∣ (8:ℕ).choose k ∨ 28 ∣ (8:ℕ).choose k := by decide
  exact (hh j hj).imp (fun h => h.trans hjd) (fun h => .inl (h.trans hjd))

end HerzogSchonheim

