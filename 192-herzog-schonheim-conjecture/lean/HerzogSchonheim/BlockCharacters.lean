module

public import HerzogSchonheim.SixMoving
public import HerzogSchonheim.FlipCount
public import HerzogSchonheim.FreeKernel

/-! # The two-block stabilizer and the minimum order of the block kernel -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Equiv Perm
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {A C : Subgroup G}

private theorem block_trans {p : ℕ} (hp : Nat.Prime p) (h : p ∣ C.normalCore.index)
    (hl : p < C.index) (hu : C.index < 2*p) :
    IsMultiplyPretransitive G (G ⧸ C) (C.index - p + 1) := by
  obtain ⟨P,_,hg,x,hx⟩ := moving_subgroup hp h (B := ⊤) (by simp [hp.not_dvd_one])
  exact long_transitive hp (primitive_of_active hp h hl hu) P hg x hx hl hu

private theorem fixed_six (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hc : C.index = 8) (ha : 5 ∣ C.normalCore.index)
    {x y : G ⧸ C} (hxy : x ≠ y) (U : Subgroup G) (hu : C.normalCore ≤ U) :
    U.relIndex (fixingSubgroup G ({x,y} : Set (G ⧸ C))) ≠ 2 := by
  let X := G ⧸ C
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  have he : Nat.card X = 8 := hc
  have ht := block_trans (by decide : Nat.Prime 5) ha (by omega) (by omega)
  rw [hc] at ht
  have ht' : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by decide) (by omega)
  let s : Set X := {x,y}
  let D := fixingSubgroup G s
  have hs : s.ncard = 2 := Set.ncard_pair hxy
  have hd : D.index = 56 := by
    have hh := ht'.index_of_fixingSubgroup_mul hs
    rw [he] at hh
    change D.index * (8-2).factorial = Nat.factorial 8 at hh
    norm_num [Nat.factorial] at hh
    omega
  obtain ⟨t,_,htc⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 4 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ,he];decide)
  have he' : (fixingSubgroup G t).index = 1680 := by
    have hh := ht.index_of_fixingSubgroup_mul htc
    rw [he] at hh
    norm_num [Nat.factorial] at hh
    omega
  let f := toPermHom G X
  have hk : f.ker = C.normalCore := C.normalCore_eq_ker.symm
  have hK (z : Set X) : C.normalCore ≤ fixingSubgroup G z := by
    rw [← hk]
    exact fun _ h => (mem_fixingSubgroup_iff G).mpr fun a _ =>
      Equiv.congr_fun (MonoidHom.mem_ker.mp h) a
  let F := f.comp D.subtype
  have hh : F.ker = C.normalCore.subgroupOf D := by rw [← hk];rfl
  have h30 : 30 ∣ F.ker.index := by
    have hi := index_dvd_of_le (hK t)
    rw [he',← relIndex_mul_index (hK s),hd] at hi
    rw [hh]
    change 30 ∣ C.normalCore.relIndex D
    change 30*56 ∣ C.normalCore.relIndex D * 56 at hi
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 56)).mp hi
  exact six_moving F (fun g => even_image hG f g) (s := s)
    (by rw [Set.ncard_compl,he,hs]) (fun g => (mem_fixingSubgroup_iff G).mp g.property)
    h30 (U := U.subgroupOf D) (by rw [hh];exact fun _ h => hu h)

private theorem fixed_seven (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hc : C.index = 9 ∨ C.index = 10) (ha : 7 ∣ C.normalCore.index)
    {x y : G ⧸ C} (hxy : x ≠ y) (U : Subgroup G) (hu : C.normalCore ≤ U) :
    U.relIndex (fixingSubgroup G ({x,y} : Set (G ⧸ C))) ≠ 2 := by
  let X := G ⧸ C
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  let s : Set X := {x,y}
  let f := toPermHom G X
  have hk : f.ker = C.normalCore := C.normalCore_eq_ker.symm
  have he : Nat.card X = C.index := rfl
  have hs : s.ncard = 2 := Set.ncard_pair hxy
  refine no_two_over_kernel hG f (by omega) (s := sᶜ.toFinset)
    (by rw [← Set.ncard_eq_toFinset_card',Set.ncard_compl,hs];omega) ?_ (by rwa [hk])
    (two_blocks hc ha x y) ?_ (by rwa [hk])
  · intro g h z hz
    exact Set.mem_toFinset.mpr fun h' => (mem_support.mp hz)
      ((mem_fixingSubgroup_iff G).mp h _ h')
  intro g h
  exact (mem_fixingSubgroup_iff G).mpr fun z _ => Equiv.congr_fun (MonoidHom.mem_ker.mp h) z

theorem block_characters (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h : A ≤ C) (h2 : A.relIndex C = 2)
    (hc : C.index = 8 ∧ 5 ∣ C.normalCore.index ∨
      (C.index = 9 ∨ C.index = 10) ∧ 7 ∣ C.normalCore.index) :
    C.index ≤ A.normalCore.relIndex C.normalCore := by
  let X := G ⧸ C
  let := Fintype.ofFinite X
  have he : Nat.card X = C.index := rfl
  have ht : IsMultiplyPretransitive G X 3 := by
    rcases hc with ⟨hc,ha⟩ | ⟨hc,ha⟩
    · have := block_trans (by decide : Nat.Prime 5) ha (by omega) (by omega)
      exact isMultiplyPretransitive_of_le (n := C.index - 5 + 1) (by omega) (by omega)
    have := block_trans (by decide : Nat.Prime 7) ha (by omega) (by omega)
    exact isMultiplyPretransitive_of_le (n := C.index - 7 + 1) (by omega) (by omega)
  have ht' : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by decide) (by omega)
  obtain ⟨v,hv,hu,hl⟩ := flip_cocycle h h2
  have hk (g : G) (hg : g ∈ C.normalCore) (x : X) : g • x = x := by
    rw [C.normalCore_eq_ker] at hg
    exact Equiv.congr_fun (MonoidHom.mem_ker.mp hg) x
  refine flip_count v hv hk hl ?_
  intro x y hxy
  by_contra! hne
  obtain ⟨u,hu,hu'⟩ := hu x
  have hh : C.normalCore ≤ fixingSubgroup G ({x,y} : Set X) :=
    fun g hg => (mem_fixingSubgroup_iff G).mpr fun z _ => hk g hg z
  refine matching (by omega) hG ht' ht v hv hxy (flip_agreement v hv hh ?_ hne) hu hu'
  rcases hc with ⟨hc,ha⟩ | ⟨hc,ha⟩
  · exact fixed_six hG hc ha hxy
  exact fixed_seven hG hc ha hxy

end HerzogSchonheim
