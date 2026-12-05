import AcyclicIndex.Paths
import AcyclicIndex.Colorings
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def starColors (f : Painting V C) (v skip : V) : Finset C :=
  (forward G skip v).biUnion fun x => (f s(v,x)).toFinset

omit [DecidableEq C] in
private theorem card_opt_le (o : Option C) : o.toFinset.card ≤ 1 := by cases o <;> simp

theorem star_bound (f : Painting V C) {v w : V} (h : G.Adj w v) :
    (starColors G f v w).card ≤ G.maxDegree-1 := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ forward G w v, 1 := Finset.sum_le_sum fun x _ => card_opt_le _
    _ = _ := by simp
    _ ≤ _ := forward_bound G h

noncomputable def far (f : Painting V C) (v : V) (a : C) : V := by
  classical
  exact if h : ∃ x, f s(v,x) = some a then h.choose else v

omit [DecidableEq V] in
theorem far_eq {f : Painting V C} (hp : Proper f) {v x : V} {a : C} (hx : f s(v,x) = some a) :
    far f v a = x := by
  classical
  have he : ∃ x, f s(v,x) = some a := ⟨x,hx⟩
  simp [far, he, hp v _ x a he.choose_spec hx]

noncomputable def blocked (f : Painting V C) (u v : V) : Finset C :=
  let U := starColors G f u v
  let W := starColors G f v u
  U ∪ W ∪ (U ∩ W).biUnion (fun a => (f s(far f u a,far f v a)).toFinset)

theorem blocked_bound (f : Painting V C) {u v : V} (h : G.Adj u v) :
    (blocked G f u v).card ≤ 2*(G.maxDegree-1) := by
  let U := starColors G f u v
  let W := starColors G f v u
  have hex : ((U ∩ W).biUnion (fun a => (f s(far f u a,far f v a)).toFinset)).card ≤ (U ∩ W).card := by
    apply Finset.card_biUnion_le.trans
    exact (sum_le_sum (g := fun _ => 1) (fun _ _ => card_opt_le _)).trans (by simp)
  have hc := Finset.card_union_add_card_inter U W
  have hu : U.card ≤ G.maxDegree-1 := star_bound G f h.symm
  have hv : W.card ≤ G.maxDegree-1 := star_bound G f h
  change ((U ∪ W) ∪ (U ∩ W).biUnion (fun a => (f s(far f u a,far f v a)).toFinset)).card ≤ _
  apply (Finset.card_union_le _ _).trans
  omega

theorem observed_star {f : Painting V C} {S : Finset (Sym2 V)} (hs : Supports S f)
    (hsub : S ⊆ G.edgeFinset) {u v x : V} (missing : s(u,v) ∉ S) {a : C}
    (hx : f s(u,x) = some a) : a ∈ starColors G f u v := by
  have he := (hs _).mp ⟨_,hx⟩
  have hadj : G.Adj u x := by simpa using hsub he
  have hne : x ≠ v := by rintro rfl; exact missing he
  exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hne, by simpa using hadj⟩, by simp [hx]⟩

theorem square_blocked {f : Painting V C} {S : Finset (Sym2 V)} (hs : Supports S f)
    (hsub : S ⊆ G.edgeFinset) (hp : Proper f) {u v x y : V} {a c : C}
    (missing : s(u,v) ∉ S) (hx : f s(u,x) = some a) (hy : f s(v,y) = some a)
    (hxy : f s(x,y) = some c) : c ∈ blocked G f u v := by
  apply mem_union_right
  apply mem_biUnion.mpr
  have missing' : s(v,u) ∉ S := by rwa [show s(v,u) = s(u,v) from Sym2.eq_swap]
  refine ⟨a,mem_inter.mpr ⟨observed_star G hs hsub missing hx, observed_star G hs hsub missing' hy⟩,?_⟩
  simp [far_eq hp hx, far_eq hp hy, hxy]

theorem proper_write {f : Painting V C} {S : Finset (Sym2 V)} (hs : Supports S f)
    (hsub : S ⊆ G.edgeFinset) (hp : Proper f) {u v : V} {c : C}
    (missing : s(u,v) ∉ S) (legal : c ∉ blocked G f u v) :
    Proper (Function.update f s(u,v) (some c)) := by
  have left : ∀ x, f s(u,x) ≠ some c := fun x hx =>
    legal (mem_union_left _ (mem_union_left _ (observed_star G hs hsub missing hx)))
  have right : ∀ x, f s(v,x) ≠ some c := fun x hx =>
    legal (mem_union_left _ (mem_union_right _ (observed_star G hs hsub (by rwa [Sym2.eq_swap]) hx)))
  intro z x y a hx hy
  simp only [Function.update_apply] at hx hy
  split_ifs at hx hy <;> first | exact hp _ _ _ _ hx hy | grind [Sym2.eq_iff]

end AcyclicIndex.Codegree
