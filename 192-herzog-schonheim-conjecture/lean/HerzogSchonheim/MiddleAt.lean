module

public import HerzogSchonheim.MiddleSlice
import all HerzogSchonheim.FiberBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The whole inner cosets and holes in a fiber -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {K J H : Subgroup G} {n p : ℕ}
    {ι : Type v} [Fintype ι] {U : ι → Subgroup G} {g : ι → G}

noncomputable def whole (K H : Subgroup G) (U : ι → Subgroup G) : Finset ι :=
  (active K U).filter fun i => H ≤ U i

noncomputable def marks (K H : Subgroup G) (U : ι → Subgroup G) : Finset ι :=
  (whole K H U).filter fun i => Mark ((U i).subgroupOf K)

set_option maxHeartbeats 850000 in
theorem packing_at [J.Normal] (h : Pad G n p) (hl : Last n p)
    (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J) (hh : MaxRated.{u,v} n p J H)
    (P : IsPartition U g) (x : G) :
    let V := fun i => (U i).subgroupOf K
    let D := (whole K H U).filter (Touch U g K x)
    let M := (marks K H U).filter (Touch U g K x)
    let T := (active H U).filter (Touch U g K x)
    density (theta n) D (fun i => (U i).relIndex K) +
        3/4 * density (theta n) M (fun i => (U i).relIndex K) +
        83/1000 * (8/35) * factorAt K H U g x ≤
      6/35 * (mass V D + 3/4 * mass V M + (1+3/4) * mass V T) := by
  intro V D M T
  have : H.Normal := hh.1.2.choose
  have hhk := hh.1.1.trans hj.1
  let S := (active K U).filter (Touch U g K x)
  have hs : D ⊆ S := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hM : M = D.filter fun i => Mark (V i) := by
    ext k
    simp [M,D,V,marks,and_comm,and_left_comm]
  have hT : T = S \ D := by
    ext i
    simp only [T,S,D,active,whole,mem_filter,mem_sdiff,mem_univ,true_and]
    exact ⟨fun ⟨he,hx⟩ => ⟨⟨fun hu => he (hhk.trans hu),hx⟩,fun h => he h.1.2⟩,
      fun ⟨⟨h,hx⟩,he⟩ => ⟨fun hu => he ⟨⟨h,hu⟩,hx⟩,hx⟩⟩
  rw [hM,hT,factorAt]
  split
  next hS =>
    obtain ⟨j,hj'⟩ := hS
    have hp : PartitionOn univ U g := by simpa [PartitionOn, IsPartition] using P
    obtain ⟨r,hr⟩ := hp.restrict K x
    have he : S = univ.filter (Touch U g K x) := by
      ext k
      simp only [S,active,mem_filter,mem_univ,true_and]
      refine and_iff_right_of_imp ?_
      intro hx ht
      have htop : V k = ⊤ := index_eq_one.mp (relIndex_eq_one.mpr ht)
      change PartitionOn _ V r at hr
      have hne := (mem_filter.mp (mem_filter.mp hj').1).2
      have hjx := (mem_filter.mp hj').2
      have heq : j = k := (hr (r j)).unique ⟨mem_filter.mpr ⟨mem_univ _,hjx⟩,mem_own V r j⟩
        ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,by rw [htop,mem_leftCoset_iff];trivial⟩
      exact hne (heq.symm ▸ ht)
    have hpr : PartitionOn S V r := by rw [he];exact hr
    have hproper (i : ι) (hi : i ∈ D) : V i ≠ ⊤ := fun ht =>
      (mem_filter.mp (mem_filter.mp (hs hi)).1).2 (relIndex_eq_one.mp (index_eq_one.mpr ht))
    have hd (i : ι) (hi : i ∈ D) (q : ℕ) (hq : q.Prime) (hd : q ∣ (V i).normalCore.index) :
        q ∈ [2,3,5,7] := by
      have hi' : H ≤ U i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hle : H.subgroupOf K ≤ (V i).normalCore :=
        normal_le_normalCore.mpr (subgroupOf_mono K hi')
      have hu : q ∣ H.index := (hd.trans (index_dvd_of_le hle)).trans (relIndex_dvd_index_of_le hhk)
      exact (List.mem_cons.mp (hl.smooth (H.index_dvd_card.trans h.hd) q hq hu)).resolve_left
        (fun e => hh.1.2.choose_spec.1 (e ▸ hu))
    have hmin := (h.minima hk hj).1
    have hv := slice_price hl hmin (hk.no_normal h) (hk.no_ten h hmin) hpr hs hproper hd
    have ha : affineAt K H U g x ↔ ∃ i ∈ D, (V i).index = 8 ∧ HasSevenFactor (V i) := by
      constructor
      · rintro ⟨i,hx,he,h8,hf⟩
        have hn : ¬K ≤ U i := fun e => by rw [relIndex_eq_one.mpr e] at h8;contradiction
        exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,he⟩,hx⟩,h8,hf⟩
      rintro ⟨i,hi,h8,hf⟩
      exact ⟨i,(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2,h8,hf⟩
    rw [ha]
    exact hv
  next hS =>
    have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    have hd : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => (Finset.notMem_empty i) (he ▸ hs hi))
    simp [hd,he,density,avg_const,flag,mass]

end HerzogSchonheim.Exponents.Middle
