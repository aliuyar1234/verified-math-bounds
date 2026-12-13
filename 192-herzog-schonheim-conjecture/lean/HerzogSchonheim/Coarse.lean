module

public import HerzogSchonheim.HalvedSupports

/-! # Divisors contributed by the projection to a smaller image -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

structure Coarse (p : ℕ) (skip miss : List ℕ) (U : ι → Subgroup G) : Prop where
  size : ∀ i, 21 ≤ (U i).index
  absent : ∀ i, (U i).index ∉ miss
  factor : ∀ i, ∃ d, d ∣ (U i).index ∧ 8 ≤ d ∧ ¬p ∣ d ∧ d ∉ skip

structure Cover where
  core : List ℕ
  gens : List ℕ
  odd : Plan
  even : Plan
  six : Plan

noncomputable def Cover.check (t : Cover) (p : ℕ) (skip miss : List ℕ) : Bool :=
  reach t.core skip [2,3,5,7] 8 8 1 &&
  t.core.all (fun r => decide (0 < r) && reach t.gens miss [p,2,3,5,7] 21 9 r) &&
  t.odd.check p (prune (join t.gens [3,5,7,p])) &&
  t.even.check p (prune (join t.gens [4,10,14,2*p])) &&
  t.six.check p (prune (join t.gens [4,6]))

theorem Cover.bound (W : Inside n p U g) {skip miss : List ℕ} (h : Coarse p skip miss U)
    (t : Cover) (ht : t.check p skip miss = true) : InnerPrice n U := by
  simp only [Cover.check,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hc,hh⟩,ho⟩,he⟩,hs⟩ := ht
  have hr (i : ι) : ByList t.gens (U i).index := by
    obtain ⟨d,hd,hl,hp,hn⟩ := h.factor i
    have hu := W.smooth ((U i).index_dvd_card.trans W.hd)
    have hq (q : ℕ) (hq : q.Prime) (he : q ∣ d) : q ∈ [2,3,5,7] :=
      (List.mem_cons.mp (hu q hq (he.trans hd))).resolve_left (fun e => hp (e ▸ he))
    obtain ⟨a,ha,had⟩ := reach_sound (by decide : 0 < 1) hc hq hl hn (one_dvd _)
    have hs' := List.all_eq_true.mp hh a ha
    rw [Bool.and_eq_true] at hs'
    obtain ⟨hpos,hta⟩ := hs'
    exact reach_sound (of_decide_eq_true hpos) hta hu (h.size i) (h.absent i) (had.trans hd)
  rcases W.halved with hq|hq|hq
  · exact Plan.sound W _ ho (fun i => join_sound (hr i) (hq i))
  · exact Plan.sound W _ he (fun i => join_sound (hr i) (hq i))
  exact Plan.sound W _ hs (fun i => join_sound (hr i) (hq i))

end HerzogSchonheim.Exponents.Table

