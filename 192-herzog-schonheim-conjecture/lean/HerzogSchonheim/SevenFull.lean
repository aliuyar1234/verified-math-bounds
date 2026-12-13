module

public import HerzogSchonheim.SevenStabilizer
public import HerzogSchonheim.EightActive
public import HerzogSchonheim.A6

/-! # Point stabilizers when both five and seven act -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm Exponents
open scoped Classical
variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X]


private theorem seven_multiple (M : Subgroup (alternatingGroup (Fin 7)))
    (h5 : 5 ∣ Nat.card M) (h7 : 7 ∣ Nat.card M) : 210 ∣ Nat.card M := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 7 h7
  have hn : ∃ x : Fin 7, x ∉ fixedPoints (zpowers z) (Fin 7) := by
    by_contra! h
    have hu : z = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact h x (⟨z,mem_zpowers z⟩ : zpowers z)
    rw [hu,orderOf_one] at hz
    contradiction
  obtain ⟨x,hx⟩ := hn
  have hp : IsPGroup 7 (zpowers z) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers,hz,pow_one])
  have he := moving_orbit (by decide : Nat.Prime 7) _ hp x hx (by simp)
  have he' : orbit M x = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ,Nat.card_fin];exact he.ge.trans (Set.ncard_le_ncard (orbit_subgroup_subset _ _)))
  let A := stabilizer M x
  have ha : A.index = 7 := by rw [show A = _ from rfl,index_stabilizer,he',Set.ncard_univ,Nat.card_fin]
  have hb : A.normalCore = ⊥ := by
    apply eq_bot_iff.mpr
    intro k hk
    change k = 1
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨g,rfl⟩ := (show y ∈ orbit M x by rw [he'];trivial)
    have hu : (g⁻¹*k*g) • x = x := mem_stabilizer_iff.mp
      (show g⁻¹*k*g ∈ stabilizer M x by simpa only [inv_inv] using hk g⁻¹)
    change k • g • x = g • x
    rw [mul_smul,mul_smul] at hu
    simpa using congrArg (g • ·) hu
  have h6 := active_interval (A := A) (by decide : Nat.Prime 5)
    (by rw [hb,index_bot];exact h5) (by omega) (by omega) (by decide : 5 ≤ 6) (by omega)
  omega

theorem seven_full (M : Subgroup (alternatingGroup (Fin 7)))
    (h5 : 5 ∣ Nat.card M) (h7 : 7 ∣ Nat.card M) : M = ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  have hc : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    rw [nat_card_alternatingGroup,Nat.card_fin];decide
  by_contra hn
  have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right
    (fun h => hn (top_unique (h.ge.trans M.normalCore_le)))
  have hl := M.index_normalCore_dvd_factorial_index
  rw [hbot,index_bot,hc] at hl
  have hmin := (by decide : Nat.Prime 7).dvd_factorial.mp (dvd_trans (by decide : 7 ∣ 2520) hl)
  have he := M.index_mul_card
  rw [hc] at he
  have hdiv := seven_multiple M h5 h7
  have hm : Nat.card M = 210 := by
    have hh := Nat.mul_le_mul_right (Nat.card M) hmin
    have := Nat.le_of_dvd (Nat.card_pos (α := M)) hdiv
    omega
  let P := Classical.arbitrary (Sylow 2 M)
  have hp : Nat.card P = 2 := by rw [P.card_eq_multiplicity,hm];decide +kernel
  have ht := (P : Subgroup M).index_mul_card
  rw [hm,hp] at ht
  have hcyc := isCyclic_of_prime_card (p := 2) hp
  have h2 : (Nat.card M).minFac = 2 := by rw [hm];decide
  let B := (MonoidHom.transferSylow P (hcyc.normalizer_le_centralizer h2)).ker
  have hu : (P : Subgroup M).index = Nat.card B := (hcyc.isComplement' h2).index_eq_card
  have hb : Nat.card (B.map M.subtype) = 105 := by
    rw [card_map_of_injective M.subtype_injective]
    omega
  have := seven_multiple (B.map M.subtype) (by rw [hb];decide) (by rw [hb];decide)
  rw [hb] at this
  contradiction

private theorem to_seven (f : G →* Perm X) (he : ∀ g, sign (f g) = 1)
    {s : Set X} (hs : sᶜ.ncard = 7)
    (hf : ∀ g, ∀ x ∈ s, f g x = x) :
    ∃ F : G →* alternatingGroup (Fin 7), F.ker = f.ker := by
  let p (x : X) := x ∉ s
  have h (g : G) (x : X) : p (f g x) ↔ p x := by
    apply not_congr
    constructor
    · intro hx
      have hh := (f g).injective (hf g _ hx)
      rwa [← hh]
    exact fun hx => (hf g x hx).symm ▸ hx
  let e := Finite.equivFinOfCardEq (α := {x // p x}) (show Nat.card {x // p x} = 7 by
    rw [← hs];exact Nat.card_coe_set_eq _)
  let r : G →* Perm {x // p x} := {
    toFun g := (f g).subtypePerm (h g)
    map_one' := by ext x; simp [subtypePerm_apply]
    map_mul' g k := by ext x;change f (g*k) x = f g (f k x);rw [map_mul];rfl }
  let F := e.permCongrHom.toMonoidHom.comp r
  have he' (g : G) : F g ∈ alternatingGroup (Fin 7) := by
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


variable [Finite G] {A C : Subgroup G}

theorem triple_no_five (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 24) (hc : C.index = 8) (hl : A ≤ C) (hk : C.normalCore ≤ A) :
    ¬5 ∣ C.normalCore.index := by
  intro h5
  let Y := G ⧸ C
  let := Fintype.ofFinite Y
  let := Classical.typeDecidableEq Y
  let f := toPermHom G Y
  let x : Y := QuotientGroup.mk (1:G)
  have hn : Nat.card Y = 8 := hc
  obtain ⟨F,hF⟩ := to_seven (f.comp A.subtype) (fun u => even_image hG f u)
    (s := {x}) (by rw [Set.ncard_compl,Set.ncard_singleton,hn])
    (by
      intro u y hy
      rw [show y = x from hy]
      exact mem_stabilizer_iff.mp (show u.val ∈ stabilizer G x by
        rw [show stabilizer G x = C from stabilizer_quotient C];exact hl u.property))
  have he : Nat.card F.range * 24 = C.normalCore.index := by
    have hker : f.ker = C.normalCore := C.normalCore_eq_ker.symm
    rw [← index_ker,hF,← ha]
    have hh : (f.comp A.subtype).ker = C.normalCore.subgroupOf A := by rw [← hker];rfl
    rw [hh]
    exact relIndex_mul_index hk
  have h7 := eight_active hG hc
  rw [← he] at h5 h7
  have htop := seven_full F.range (by omega) (by omega)
  have hu := C.index_normalCore_dvd_factorial_index
  rw [← he,htop,card_top,nat_card_alternatingGroup,Nat.card_fin,hc] at hu
  exact (by decide : ¬(Nat.factorial 7 / 2) * 24 ∣ Nat.factorial 8) hu

end HerzogSchonheim
