import Rota.Ends.Transport

namespace Rota.Ends
open Set Initial Reduction Matroid Function

def Free (M : Board) (Y : Row → Part) (k : Nat) :=
  ∀ S : Part, rk M S = k+1 ∨ rk M S = k+2 →
    (∀ i, rk M S ≤ (Y i ∩ S).ncard) → False

structure Parts (M : Board) (Y : Row → Part) (K T : Part) (Z : Row → Part) : Prop where
  input : Input M
  base : ∀ i, M.IsBase (Y i)
  sep : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  free : Free M Y (rk M K)
  ki : M.Indep K
  kt : K ⊆ T
  ct : M.closure T = T
  rt : rk M T = rk M K + 4
  y : ∀ i, Z i ⊆ Y i
  t : ∀ i, Z i ⊆ T
  size : ∀ i, (Z i).ncard = 4
  root : ∀ i, ∃ U ⊆ Y i, Disjoint U (Z i) ∧ U.ncard = rk M K ∧ M.closure U = M.closure K

variable {M : Board} {Y Z : Row → Part} {K T : Part} {f : Grid → Point}

namespace Parts
variable (h : Parts M Y K T Z)
include h

theorem enumerate :
    ∃ f : Grid → Point, Injective f ∧ (∀ i, f '' band i = Z i) := by
  have ex (i) : ∃ a : Col → Point, Injective a ∧ range a = Z i := by
    let B := (Set.toFinite (Z i)).toFinset
    have mem : (B : Part) = Z i := by simp [B]
    have card : Fintype.card B = 4 := by
      rw [Fintype.card_coe,← ncard_coe_finset,mem,h.size]
    let b := (Fintype.equivFinOfCardEq card).symm
    refine ⟨fun j => (b j).val,Subtype.val_injective.comp b.injective,?_⟩
    rw [← mem]
    ext x
    exact ⟨by rintro ⟨j,rfl⟩; exact (b j).property,fun m => ⟨b.symm ⟨x,m⟩,by simp⟩⟩
  choose a inj eq using ex
  refine ⟨fun x => a x.1 x.2,?_,fun i => by rw [band,← range_comp]; exact eq i⟩
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  change a i s = a j t at e
  have m (i s) : a i s ∈ Y i := h.y i (by rw [← eq]; exact mem_range_self s)
  have ij : i = j := by
    by_contra ne
    exact disjoint_left.mp (h.sep _ _ ne) (m i s) (e.symm ▸ m j t)
  subst j; exact Prod.ext rfl (inj i e)

theorem rk_piece (i) {X : Part} (sub : X ⊆ Z i) :
    rk M (K ∪ X) = rk M K + X.ncard := by
  obtain ⟨U,hu,dis,sz,cl⟩ := h.root i
  have ind := (h.base i).indep.subset (union_subset hu (sub.trans (h.y i)))
  rw [← left_cl,← cl,left_cl,rk_ind ind,ncard_union_eq (dis.mono_right sub),sz]

variable (fi : Injective f) (eq : ∀ i, f '' band i = Z i)
include fi eq

theorem window : Window M K T f := by
  have hit (x : Grid) : f x ∈ T := h.t x.1 (by
    rw [← eq]; exact mem_image_of_mem _ (mem_band.mpr rfl))
  have card := ncard_le_ncard (range_subset_iff.mpr hit)
  rw [ncard_range_of_injective fi,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at card
  exact ⟨h.input,h.ki,h.kt,h.ct,h.rt,card,hit⟩

theorem bases (i) : (minor M K f).IsBase (band i) := by
  have val := minor_rank h.ki f (band i)
  rw [eq,h.rk_piece i Subset.rfl,h.size] at val
  have num : ((minor M K f).eRk (band i)).toNat = 4 := by omega
  have rk4 : (minor M K f).eRk (band i) = 4 := by
    rw [← ENat.natCast_toNat (eRk_ne_top_iff.mpr ((minor M K f).isRkFinite_of_finite
      (Set.toFinite (band i)))),num]; rfl
  have ind : (minor M K f).Indep (band i) := by
    apply (indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
    have sz := h.size i
    rw [← eq,ncard_image_of_injective _ fi] at sz
    rw [rk4,← (Set.toFinite _).cast_ncard_eq,sz]; rfl
  apply ind.isBase_of_eRk_ge (Set.toFinite _)
  have bound := rk_mono M (union_subset h.kt (show f '' univ ⊆ T from
    image_subset_iff.mpr (fun x _ => (h.window fi eq).into x)))
  rw [minor_rank h.ki,h.rt] at bound
  have le : ((minor M K f).eRk univ).toNat ≤ 4 := by omega
  rw [rk4,← Matroid.eRk_univ_eq,
    ← ENat.natCast_toNat (eRk_ne_top_iff.mpr ((minor M K f).isRkFinite_of_finite (Set.toFinite univ)))]
  exact_mod_cast le

theorem apart : Apart (minor M K f) := by
  intro X k hk size
  let S := M.closure (K ∪ f '' X)
  have hit (i) : rk M K + k ≤ (Y i ∩ S).ncard := by
    let W := f '' (X ∩ band i)
    have sub : W ⊆ Z i := by rw [← eq]; exact image_mono inter_subset_right
    have wx : W ⊆ f '' X := image_mono inter_subset_left
    have card : W.ncard = k := by
      unfold W
      rw [ncard_image_of_injective _ fi,← Nat.cast_inj (R := ℕ∞),(Set.toFinite _).cast_ncard_eq,size]
    obtain ⟨U,hu,dis,sz,cl⟩ := h.root i
    have us : U ⊆ S := (h.input.inside U).trans (cl.subset.trans
      (M.closure_subset_closure subset_union_left))
    have ws : W ⊆ S := wx.trans (subset_union_right.trans (h.input.inside _))
    have le := ncard_le_ncard (subset_inter (union_subset hu (sub.trans (h.y i))) (union_subset us ws))
    rwa [ncard_union_eq (dis.mono_right sub),sz,card] at le
  have low := ind_le ((h.base 0).indep.subset (inter_subset_left (t := S))) inter_subset_right
  have hi : rk M K + k < rk M S := by
    by_contra! fail
    have s := le_antisymm fail ((hit 0).trans low)
    exact h.free S (by rw [s]; rcases hk with rfl|rfl <;> simp) (fun i => fail.trans (hit i))
  unfold S at hi
  rw [rk_cl,minor_rank h.ki] at hi
  have fin := eRk_ne_top_iff.mpr ((minor M K f).isRkFinite_of_finite (Set.toFinite X))
  rw [← ENat.natCast_toNat fin]
  exact_mod_cast (show k+1 ≤ ((minor M K f).eRk X).toNat by omega)

end Parts
end Rota.Ends
