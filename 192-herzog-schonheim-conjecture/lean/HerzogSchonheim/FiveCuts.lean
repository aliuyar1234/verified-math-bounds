module

public import HerzogSchonheim.TenExclude

/-! # At most three invariant five-element subsets on fifteen letters -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    {A B : Subgroup G}

def cuts (P : Sylow 5 G) (X : Type*) [MulAction G X] : Set (Set X) :=
  {s | s.ncard = 5 ∧ s ∈ fixedPoints P (Set X)}

def cutsAt (P : Sylow 5 G) (X : Type*) [MulAction G X] (k : ℕ) : Set (Set X) :=
  {s | s ∈ cuts P X ∧ (stabilizer G s).index = k}

theorem cuts_three (P : Sylow 5 G) (hc : Nat.card X = 15) : (cuts P X).ncard ≤ 3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Set X)
  let T := (cuts P X).toFinset
  let L (s : Set X) := s.toFinset
  have he (s : Set X) (h : s ∈ T) : s ∈ cuts P X := Set.mem_toFinset.mp h
  have ho (s : Set X) (h : s ∈ T) (x : X) (hx : x ∈ s) : orbit P x = s := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨g,rfl⟩
      exact ((he s h).2 g) ▸ Set.smul_mem_smul_set (a := g) hx
    have hh := orbit_multiple (P : Subgroup G) x
    rw [hc] at hh
    have h5 := ((by decide : Nat.Prime 5).dvd_mul.mp ((by decide : 5 ∣ 15).trans hh)).resolve_right
      P.not_dvd_index
    rw [(he s h).1]
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩) h5
  have hd : (T : Set (Set X)).PairwiseDisjoint L := by
    intro s hs t ht hn
    refine Finset.disjoint_left.mpr fun x hx hx' => hn ?_
    exact (ho _ hs _ (Set.mem_toFinset.mp hx)).symm.trans (ho _ ht _ (Set.mem_toFinset.mp hx'))
  have hh := (T.biUnion L).card_le_univ
  rw [card_biUnion hd,← Nat.card_eq_fintype_card,hc] at hh
  have ht : ∀ s ∈ T, (L s).card = 5 := fun s h => by
    rw [← Set.ncard_coe_finset,show (↑(L s) : Set X) = s by simp [L],(he s h).1]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  have hu : T.card = (cuts P X).ncard := by rw [← Set.ncard_coe_finset];simp [T]
  rw [← hu]
  omega

omit [Finite G] [IsPretransitive G X] in
theorem cuts_mod (P : Sylow 5 G) {s : Set X} (hs : s.ncard = 5) :
    (stabilizer G s).index % 5 ≤ (cutsAt P X (stabilizer G s).index).ncard := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := P.isPGroup'.card_modEq_card_fixedPoints (orbit G s)
  let f : fixedPoints P (orbit G s) → cutsAt P X (stabilizer G s).index := fun t =>
    ⟨t.val.val,by
      have ht : t.val.val ∈ fixedPoints P (Set X) := fun g => congrArg Subtype.val (t.property g)
      obtain ⟨g,hg⟩ := t.val.property
      refine ⟨⟨by rw [← hg,Set.ncard_smul_set,hs],ht⟩,?_⟩
      rw [← hg,index_stabilizer,orbit_smul,index_stabilizer]⟩
  have hi : Function.Injective f := by
    intro u v h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hl := Nat.card_le_card_of_injective f hi
  rw [Nat.card_coe_set_eq] at he
  rw [Nat.card_coe_set_eq (cutsAt P X _)] at hl
  unfold Nat.ModEq at he
  rw [index_stabilizer] at hl ⊢
  rw [he]
  exact (Nat.mod_le _ _).trans hl

end HerzogSchonheim.Exponents

