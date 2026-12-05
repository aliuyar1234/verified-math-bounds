import AcyclicIndex.Colorings
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

def Alternates (f : Painting V C) (a b : C) : List (Sym2 V) → Prop
  | [] => True
  | e::es => f e = some a ∧ Alternates f b a es

omit [Fintype V]  [DecidableEq V]  [DecidableEq C] in
theorem agree_on_path {f g : Painting V C} (es : List (Sym2 V)) (a b : C)
    (hf : Alternates f a b es) (hg : Alternates g a b es) :
    ∀ e ∈ es, f e = g e := by
  induction es generalizing a b with
  | nil => simp
  | cons e es ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf.1.trans hg.1.symm
    · exact ih b a hf.2 hg.2 x hx

/-- Only simple paths in the old support can be charged. -/
noncomputable def fiber (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) (e : Sym2 V)
    (es : List (Sym2 V)) : Finset (Painting V C × C) := by
  classical
  exact ((colorings L S) ×ˢ (L e)).filter fun (f,c) =>
    es.Nodup ∧ es.toFinset ⊆ S ∧ ∃ a, Alternates f a c es

theorem fiber_bound (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) (e : Sym2 V)
    (p q : Sym2 V) (rest : List (Sym2 V)) :
    (fiber L S e (p::q::rest)).card ≤ (colorings L (S \ rest.toFinset)).card := by
  classical
  let T := S \ rest.toFinset
  apply Finset.card_le_card_of_injOn (fun fc => mask T fc.1)
  · intro fc h
    exact restrict_coloring (mem_product.mp (mem_filter.mp h).1).1 sdiff_subset
  · intro fc hfc gd hgd he
    obtain ⟨f,c⟩ := fc
    obtain ⟨g,d⟩ := gd
    obtain ⟨hfl, hn, hsub, a, hfa⟩ := mem_filter.mp hfc
    obtain ⟨hgl, _, _, b, hgb⟩ := mem_filter.mp hgd
    have hs := (mem_colorings.mp (mem_product.mp hfl).1).2.1
    have ht := (mem_colorings.mp (mem_product.mp hgl).1).2.1
    have hp : p ∈ T := by
      exact mem_sdiff.mpr ⟨hsub (by simp), by simpa using (List.nodup_cons.mp hn).1 ∘ List.mem_cons_of_mem q⟩
    have hq : q ∈ T := by
      exact mem_sdiff.mpr ⟨hsub (by simp), by simpa using (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1⟩
    have atKey (x) (hx : x ∈ T) : f x = g x := by simpa [mask,hx] using congrFun he x
    have hab : a = b := Option.some.inj (hfa.1.symm.trans ((atKey p hp).trans hgb.1))
    have hcd : c = d := Option.some.inj (hfa.2.1.symm.trans ((atKey q hq).trans hgb.2.1))
    subst b
    subst d
    congr 1
    funext x
    by_cases hr : x ∈ rest
    · exact agree_on_path rest a c hfa.2.2 hgb.2.2 x hr
    by_cases hx : x ∈ S
    · exact atKey x (mem_sdiff.mpr ⟨hx,by simpa using hr⟩)
    · have off (k : Painting V C) (hk : Supports S k) : k x = none := by
        cases hh : k x with
        | none => rfl
        | some z => exact (hx ((hk x).mp ⟨z,hh⟩)).elim
      exact (off _ hs).trans (off _ ht).symm

end AcyclicIndex.Codegree
