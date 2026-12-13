module

public import HerzogSchonheim.KernelPrice
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Positivity

/-! # Lifting an arbitrary terminal bound along a solvable quotient -/

public section
namespace HerzogSchonheim
open Finset
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {Q : Type u} [Group Q] {n : ℕ}

theorem TerminalPrice.pull (f : Q ≃* G) (h : TerminalPrice.{u,v} n G) :
    TerminalPrice.{u,v} n Q := by
  intro I _ H g P ht
  let π := f.toMonoidHom
  have hk (i : I) : π.ker ≤ H i := by rw [π.ker_eq_bot f.injective]; exact bot_le
  have he (i : I) := (H i).index_map_eq (f := π) f.surjective (hk i)
  have he' : indices (fun i => (H i).map π) univ = indices H univ := by
    unfold indices
    simp_rw [he]
  rw [← he']
  apply h _ _ (P.map π f.surjective hk)
  intro i hi
  apply ht i
  have hu := he i
  rw [hi,Subgroup.index_top] at hu
  exact Subgroup.index_eq_one.mp hu.symm

private theorem terminal_top [Finite G] (hn : 0 < n) (h : TerminalPrice.{u,v} n G) :
    Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) (⊤ : Subgroup G) := by
  classical
  intro I T S H g P hs
  rcases S.eq_empty_or_nonempty with h0 | h0
  · simp [h0,indices,hits,mass]
  obtain ⟨i,hi⟩ := h0
  have ht (j : I) (hj : j ∈ T) : H j ≠ ⊤ := by
    intro he
    have e : i = j := (P (g i)).unique ⟨((hs i).mp hi).1,mem_own H g i⟩
      ⟨hj,by rw [he,mem_leftCoset_iff];trivial⟩
    exact ((hs i).mp hi).2 (by rw [e,he])
  have eq : S = T := by
    ext j
    rw [hs]
    exact and_iff_left_of_imp fun hj hle => ht j hj (top_unique hle)
  subst S
  have pm : mass H T = 1 := by
    unfold mass
    rw [← T.sum_attach]
    exact P.onSubtype.mass
  rw [pm,mul_one]
  have hi' : indices H T = indices (fun i : T => H i.val) univ := by
    ext d
    simp [indices]
  rw [hi']
  exact (cost_le hn).mp (h _ _ P.onSubtype (fun j => ht j.val j.property))

variable [Finite G]

private theorem solvable_step [Group.IsSolvable Q] (f : G →* Q) (h : f.ker ≠ ⊤) :
    ∃ B : Subgroup G, B.Normal ∧ B.index.Prime ∧ f.ker ≤ B := by
  have ht : 1 < Nat.card f.range := by
    rw [← Subgroup.index_ker]
    exact Subgroup.one_lt_index_of_ne_top h
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have : Nontrivial f.range := Finite.one_lt_card_iff_nontrivial.mp ht
  let C := commutator f.range
  have hC : C ≠ ⊤ := (Group.IsSolvable.commutator_lt_top_of_nontrivial f.range).ne
  have : IsMulCommutative (f.range ⧸ C) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (Subgroup.one_lt_index_of_ne_top hC).ne'
  obtain ⟨K,he,hk⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (G := f.range ⧸ C) hpd
  let π := (QuotientGroup.mk' C).comp f.rangeRestrict
  have hs : Function.Surjective π :=
    (QuotientGroup.mk'_surjective C).comp f.rangeRestrict_surjective
  refine ⟨K.comap π,inferInstance,?_,?_⟩
  · rw [Subgroup.index_comap_of_surjective K hs,he]
    exact hp
  · intro x hx
    have he : f.rangeRestrict x = 1 := Subtype.ext (MonoidHom.mem_ker.mp hx)
    change QuotientGroup.mk' C (f.rangeRestrict x) ∈ K
    rw [he,map_one]
    exact K.one_mem

theorem TerminalPrice.lift [Group.IsSolvable Q] (hn : 0 < n) (hd : Nat.card G ∣ n)
    (f : G →* Q) (h : TerminalPrice.{u,v} n f.ker) :
    Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) f.ker := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases ht : f.ker = ⊤
    · rw [ht] at h ⊢
      exact terminal_top hn (h.pull Subgroup.topEquiv.symm)
    obtain ⟨B,hB,hp,hf⟩ := solvable_step f ht
    have hlt : Nat.card B < Nat.card G := by
      conv_rhs => rw [← B.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    let ψ := f.comp B.subtype
    have hψ : ψ.ker = f.ker.subgroupOf B := rfl
    have hu : TerminalPrice.{u,v} n ψ.ker := by
      rw [hψ]
      exact h.pull (Subgroup.subgroupOfEquivOfLe hf)
    have hc : Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) ψ.ker := ih _ (hlt.trans_eq he) (G := B) (B.card_subgroup_dvd_card.trans hd) ψ hu rfl
    have hx : Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) (ψ.ker.map B.subtype) := hc.extend hp (by rw [sq];exact dvd_mul_of_dvd_left hd _)
    rw [hψ,Subgroup.map_subgroupOf_eq_of_le hf] at hx
    exact hx

theorem IsPartition.inactive_of_solvable {N : Subgroup G} [N.Normal]
    [Group.IsSolvable (G ⧸ N)] (hn : 1 < n) (hd : Nat.card G ∣ n)
    (h : TerminalPrice.{u,v} n N)
    {I : Type v} [Fintype I] {U : I → Subgroup G} {a : I → G} (P : IsPartition U a)
    (hi : Function.Injective fun i => (U i).index) : N ≤ core U := by
  classical
  have ht : Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) N := by
    have hk : TerminalPrice.{u,v} n (QuotientGroup.mk' N).ker := by
      rwa [QuotientGroup.ker_mk']
    have hv : Comparison.{u,v} (n^2) ((n:ℚ)^2 * rate n) (QuotientGroup.mk' N).ker := hk.lift (by omega) hd (QuotientGroup.mk' N)
    rwa [QuotientGroup.ker_mk'] at hv
  refine le_iInf fun i => Subgroup.normal_le_normalCore.mpr ?_
  by_contra hb
  let S := univ.filter (fun j => ¬N ≤ U j)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have pd (d : ℕ) (hm : d ∈ indices U S) : d ∣ n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact (U j).index_dvd_card.trans hd
  have hlo := strict_atoms hn (hs.image fun j => (U j).index) pd
  rw [sum_image hi.injOn] at hlo
  have po : PartitionOn univ U a := by simpa [PartitionOn, IsPartition] using P
  exact hlo.not_ge (ht univ S U a po (fun j => mem_filter))

end HerzogSchonheim
