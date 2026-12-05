import AcyclicIndex.Available
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace AcyclicIndex.Codegree
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable def keyed {K A : Type*} (ks : Finset K) (options : K → Finset A) : Finset (K × A) := by
  classical
  exact ks.biUnion fun k => (options k).image (k,·)

theorem keyed_mem {K A : Type*} {ks : Finset K} {opts : K → Finset A} {k : K} {a : A} :
    (k,a) ∈ keyed ks opts ↔ k ∈ ks ∧ a ∈ opts k := by
  classical
  simp [keyed]

theorem keyed_card {K A : Type*} (ks : Finset K) (opts : K → Finset A) :
    (keyed ks opts).card = ∑ k ∈ ks, (opts k).card := by
  classical
  unfold keyed
  rw [card_biUnion]
  · apply sum_congr rfl
    intro k _
    exact card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
  · intro k _ l _ ne
    apply disjoint_left.mpr
    intro z hk hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    obtain ⟨b,_,h⟩ := mem_image.mp hl
    exact ne (Prod.mk.inj h).1.symm

variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def eligible (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) (u v : V) :=
  keyed (colorings L S) fun f => L s(u,v) \ blocked G f u v

theorem eligible_lower (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) {u v : V} (adj : G.Adj u v) :
    (colorings L S).card*(L s(u,v)).card ≤
    (eligible G L S u v).card + 2*(G.maxDegree-1)*(colorings L S).card := by
  classical
  rw [eligible,keyed_card]
  let Z := colorings L S
  calc
    _ = ∑ _f ∈ Z, (L s(u,v)).card := by simp [Z]
    _ ≤ ∑ f ∈ Z, ((L s(u,v) \ blocked G f u v).card + 2*(G.maxDegree-1)) := by
      apply sum_le_sum
      intro f _
      have h := Finset.card_le_card (show L s(u,v) ⊆ (L s(u,v) \ blocked G f u v) ∪ blocked G f u v from by
        intro c hc
        by_cases h : c ∈ blocked G f u v <;> simp [h,hc])
      have hu := Finset.card_union_le (L s(u,v) \ blocked G f u v) (blocked G f u v)
      have hb := blocked_bound G f adj
      omega
    _ = _ := by simp [Z,sum_add_distrib,Nat.mul_comm]

noncomputable def successes (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) (u v : V) := by
  classical
  exact (eligible G L S u v).filter (fun (f,c) => Acyclic (Function.update f s(u,v) (some c)))

theorem successes_bound (L : Sym2 V → Finset C) (S : Finset (Sym2 V)) {u v : V}
    (sub : S ⊆ G.edgeFinset) (missing : s(u,v) ∉ S) :
    (successes G L S u v).card ≤ (colorings L (insert s(u,v) S)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun (f,c) => Function.update f s(u,v) (some c))
  · intro fc hh
    obtain ⟨f,c⟩ := fc
    obtain ⟨he,hacyc⟩ := mem_filter.mp hh
    obtain ⟨hf,hc⟩ := keyed_mem.mp he
    obtain ⟨hlist,hs,hproper,ha⟩ := mem_colorings.mp hf
    obtain ⟨hc,legal⟩ := mem_sdiff.mp hc
    apply mem_colorings.mpr
    refine ⟨?_,?_,proper_write G hs sub hproper missing legal,hacyc⟩
    · intro e a he
      by_cases h : e = s(u,v)
      · subst e; simp at he; simpa [← he] using hc
      · exact hlist e a (by simpa [Function.update_of_ne h] using he)
    · intro e
      by_cases h : e = s(u,v)
      · subst e; simp
      · simp [h,hs e]
  · rintro ⟨f,c⟩ hf ⟨g,d⟩ hg he
    have supp (k : Painting V C) (z : C) (h : (k,z) ∈ successes G L S u v) : Supports S k :=
      (mem_colorings.mp (keyed_mem.mp (mem_filter.mp h).1).1).2.1
    have off (k : Painting V C) (h : Supports S k) : k s(u,v) = none := by
      cases he : k s(u,v) with
      | none => rfl
      | some z => exact (missing ((h _).mp ⟨_,he⟩)).elim
    apply Prod.ext
    · funext e
      by_cases h : e = s(u,v)
      · subst e; exact (off _ (supp _ _ hf)).trans (off _ (supp _ _ hg)).symm
      · simpa [Function.update_of_ne h] using congrFun he e
    · simpa using congrFun he s(u,v)

end AcyclicIndex.Codegree
