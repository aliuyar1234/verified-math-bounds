module

public import HerzogSchonheim.SevenStabilizer
public import HerzogSchonheim.A6

/-! # Two-point stabilizers on eight blocks when five acts -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Exponents
open scoped Classical
variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X]

private theorem six_no_half {M : Subgroup (alternatingGroup (Fin 6))}
    (hd : 30 ∣ Nat.card M) {U : Subgroup (alternatingGroup (Fin 6))}
    (hu : U ≤ M) : U.relIndex M ≠ 2 := by
  intro hi
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have he := M.index_mul_card
  rw [six_card] at he
  have hm : M.index ∣ 12 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,mul_left_comm] at he
    exact ⟨k,by omega⟩
  have hl := relIndex_mul_index hu
  rw [hi] at hl
  have hv : M.index = 1 ∨ M.index ∈ deg360 := by
    by_cases h : M = ⊤
    · exact .inl (index_eq_one.mpr h)
    exact .inr (simple360_list six_card six_orders M h)
  have hp : M.index ≠ 0 := index_ne_zero_of_finite
  have hn := simple360_list six_card six_orders U (fun e => by rw [e,index_top] at hl;omega)
  rw [← hl] at hn
  exact (by decide : ∀ i ∈ Finset.Icc 1 12, i ∣ 12 → i = 1 ∨ i ∈ deg360 →
    2*i ∉ deg360) _ (Finset.mem_Icc.mpr ⟨by omega,Nat.le_of_dvd (by decide) hm⟩) hm hv hn

private theorem to_six (f : G →* Perm X) (he : ∀ g, sign (f g) = 1)
    {s : Set X} (hs : sᶜ.ncard = 6)
    (hf : ∀ g, ∀ x ∈ s, f g x = x) :
    ∃ F : G →* alternatingGroup (Fin 6), F.ker = f.ker := by
  let p (x : X) := x ∉ s
  have h (g : G) (x : X) : p (f g x) ↔ p x := by
    apply not_congr
    constructor
    · intro hx
      have hh := (f g).injective (hf g _ hx)
      rwa [← hh]
    exact fun hx => (hf g x hx).symm ▸ hx
  let e := Finite.equivFinOfCardEq (α := {x // p x}) (show Nat.card {x // p x} = 6 by
    rw [← hs];exact Nat.card_coe_set_eq _)
  let r : G →* Perm {x // p x} := {
    toFun g := (f g).subtypePerm (h g)
    map_one' := by ext x; simp [subtypePerm_apply]
    map_mul' g k := by ext x;change f (g*k) x = f g (f k x);rw [map_mul];rfl }
  let F := e.permCongrHom.toMonoidHom.comp r
  have he' (g : G) : F g ∈ alternatingGroup (Fin 6) := by
    apply mem_alternatingGroup.mpr
    change sign (e.permCongr ((f g).subtypePerm (h g))) = 1
    rw [sign_permCongr]
    exact (sign_subtypePerm (f g) (p := p) (h g) (fun x hx hh => hx (hf g x hh))).trans (he g)
  refine ⟨F.codRestrict _ he',?_⟩
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
  change e.permCongrHom (r g) = 1 ↔ f g = 1
  rw [← map_one e.permCongrHom,e.permCongrHom.injective.eq_iff]
  constructor
  · intro hg
    ext x
    by_cases hx : x ∈ s
    · exact hf g x hx
    exact congrArg Subtype.val (Equiv.congr_fun hg (⟨x,hx⟩ : {x // p x}))
  intro hg
  ext x
  change f g x = x
  rw [hg];rfl

theorem six_moving (f : G →* Perm X) (he : ∀ g, sign (f g) = 1)
    {s : Set X} (hs : sᶜ.ncard = 6)
    (hf : ∀ g, ∀ x ∈ s, f g x = x)
    (hd : 30 ∣ f.ker.index) {U : Subgroup G} (hu : f.ker ≤ U) : U.index ≠ 2 := by
  obtain ⟨F,hF⟩ := to_six f he hs hf
  rw [← hF,index_ker] at hd
  have hh := six_no_half hd (U.map_le_range F)
  intro hi
  apply hh
  rw [relIndex,show (U.map F).subgroupOf F.range = U.map F.rangeRestrict from by
    ext x
    constructor
    · rintro ⟨g,hg,e⟩
      exact ⟨g,hg,Subtype.ext e⟩
    rintro ⟨g,hg,e⟩
    exact ⟨g,hg,congrArg Subtype.val e⟩]
  rw [index_map_eq _ F.rangeRestrict_surjective (by rwa [MonoidHom.ker_rangeRestrict,hF]),hi]

end HerzogSchonheim
