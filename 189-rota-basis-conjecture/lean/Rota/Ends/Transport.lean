import Rota.Ends.Contribution
import Rota.Ends.Reindex

namespace Rota.Ends
open Set Initial Reduction Matroid Function Fifteen

def image (f : Grid → Point) (s : Nat) := f '' cells s
noncomputable def minor (M : Board) (K : Part) (f : Grid → Point) := (M ／ K).comap f

theorem img_union (f : Grid → Point) (s t : Nat) :
    image f (s ||| t) = image f s ∪ image f t := by rw [image,cell_union,image_union]; rfl

def tips (f : Grid → Point) (u : Nat) (z : Tip) :=
  f (z.1,atCol u z.1 (if z.2 then 3 else 2))

theorem img_edge (f : Grid → Point) (u : Nat) (o : Order) (i : Row) :
    image f (edge u o i) = pair (tips f u) o i := by
  rw [edge,image,cell_union,cell_mask,cell_mask,image_union,image_singleton,image_singleton,
    union_singleton,pair_comm]
  unfold pair tips endAt outCol inCol
  cases o.val.testBit (i+1 : Row).val <;> simp

theorem img_triple (f : Grid → Point) (u : Nat) (j : Col) :
    image f (triple u j) = range (fun i => f (i,atCol u i j)) := by
  rw [triple,image,cell_union,cell_union,cell_mask,cell_mask,cell_mask,
    image_union,image_union,image_singleton,image_singleton,image_singleton,Split.range3]
  ext x; simp only [mem_union,mem_singleton_iff,mem_insert_iff]; tauto

variable {M : Board} {K T : Part} {f : Grid → Point} {u : Nat} {o : Order}

theorem minor_rank (ind : M.Indep K) (f : Grid → Point) (S : Set Grid) :
    rk M (K ∪ f '' S) = rk M K + ((minor M K f).eRk S).toNat := by
  have eq := Residual.contraction ind (f '' S)
  rw [← Nat.cast_inj (R := ℕ∞),Nat.cast_add,cast_rk,cast_rk,
    ENat.natCast_toNat (eRk_ne_top_iff.mpr ((minor M K f).isRkFinite_of_finite (Set.toFinite _))),
    minor,eRk_comap,ind.eRk_eq_encard,add_comm,eq,union_comm]

structure Window (M : Board) (K T : Part) (f : Grid → Point) : Prop where
  input : Input M
  base : M.Indep K
  kt : K ⊆ T
  ct : M.closure T = T
  rt : rk M T = rk M K + 4
  many : 12 ≤ T.ncard
  into : ∀ x, f x ∈ T

noncomputable def plane (M : Board) (K : Part) (f : Grid → Point) (u : Nat) (j : Col) :=
  M.closure (K ∪ image f (triple u j))

namespace Window
variable (h : Window M K T f)
include h

theorem value (s) :
    rk M (K ∪ image f s) = rk M K + rank (minor M K f) s :=
  minor_rank h.base f (cells s)

theorem sub (s) : image f s ⊆ T := by rintro _ ⟨x,_,rfl⟩; exact h.into x

theorem span (s) (le : 4 ≤ rank (minor M K f) s) :
    rk M (K ∪ image f s) = rk M T := by
  refine le_antisymm (rk_mono M (union_subset h.kt (h.sub _))) ?_
  rw [h.rt,h.value]; omega

theorem frame (h0 : proper (rank (minor M K f)) u) :
    Interval M K T (plane M K f u 0) (plane M K f u 1) := by
  have inT (j) : plane M K f u j ⊆ T := by
    have le := M.closure_subset_closure (union_subset h.kt (h.sub (triple u j)))
    rwa [h.ct] at le
  have ht (j) (lo : 3 ≤ rank (minor M K f) (triple u j)) : rk M (plane M K f u j) = rk M K + 3 := by
    have ge := h.value (triple u j)
    have ub : rk M (K ∪ image f (triple u j)) ≤ rk M K + 3 := by
      rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,cast_rk,cast_rk]
      apply (M.eRk_union_le_eRk_add_encard _ _).trans
      apply add_le_add_right
      rw [img_triple]
      rw [← image_univ]; apply (encard_image_le _ _).trans; rw [encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
    rw [plane,rk_cl]; omega
  refine ⟨h.input,h.kt,M.closure_closure _,M.closure_closure _,h.ct,
    subset_union_left.trans (h.input.inside _),subset_union_left.trans (h.input.inside _),
    inT _,inT _,h.rt,ht _ h0.1,ht _ h0.2.1,?_,h.many⟩
  have hs := h.span _ h0.2.2
  rw [img_union] at hs
  rw [plane,plane,left_cl,right_cl,← union_union_distrib_left,hs]

theorem admissible (g : good (rank (minor M K f)) u o) :
    Admissible M K T (tips f u) o := by
  have a (i) (ok : spans (rank (minor M K f)) u o i) :
      rk M (K ∪ (pair (tips f u) o i ∪ pair (tips f u) o (i+2))) = rk M T := by
    have eq := h.span _ ok
    rwa [img_union,img_edge,img_edge] at eq
  have h0 := a 0 g.2.1
  have h1 := a 1 g.2.2.1
  have h2 := a 2 g.2.2.2
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact h0 | exact h1 | exact h2 |
    (rw [union_comm (pair _ _ _)]; first | exact h0 | exact h1 | exact h2)

theorem contains {j : Col} {s : Nat} (g : 3 ≤ rank (minor M K f) (triple u j))
    (small : rank (minor M K f) (triple u j ||| s) < 4) :
    image f s ⊆ plane M K f u j := by
  have le := h.value (triple u j ||| s)
  rw [img_union,← union_assoc] at le
  have ge := h.value (triple u j)
  have eq := same_span (M := M) (subset_union_left (s := K ∪ image f (triple u j))
    (t := image f s)) (by omega)
  rw [plane,eq]; exact subset_union_right.trans (h.input.inside _)

theorem escapes {j : Col} {s : Nat} (rj : rk M (plane M K f u j) = rk M K + 3)
    (big : 4 ≤ rank (minor M K f) (triple u j ||| s)) :
    ¬ image f s ⊆ plane M K f u j := by
  intro sub'
  have all := h.span _ big
  rw [img_union,← union_assoc] at all
  have le := rk_mono M (union_subset (h.input.inside (K ∪ image f (triple u j))) sub')
  rw [all,h.rt,show rk M (M.closure (K ∪ image f (triple u j))) = _ from rj] at le
  omega

end Window
end Rota.Ends
