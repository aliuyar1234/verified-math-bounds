module

public import HerzogSchonheim.LevelShift
public import HerzogSchonheim.LastMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Level bounds in fibers with and without a binary eight-point action -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] {K J H : Subgroup G} {n p : ℕ}
    {ι : Type v} [Fintype ι] {U : ι → Subgroup G} {g : ι → G}

def affineAt (K H : Subgroup G) (U : ι → Subgroup G) (g : ι → G) (x : G) : Prop :=
  ∃ i, Touch U g K x i ∧ H ≤ U i ∧ (U i).relIndex K = 8 ∧ HasSevenFactor ((U i).subgroupOf K)

noncomputable def factorAt (K H : Subgroup G) (U : ι → Subgroup G) (g : ι → G) (x : G) : ℚ :=
  if ((active K U).filter (Touch U g K x)).Nonempty then saving (affineAt K H U g x) else 0

variable [Fintype G]

noncomputable def loadAt (K H : Subgroup G) (U : ι → Subgroup G) (g : ι → G) : ℚ :=
  (∑ x : G, factorAt K H U g x) / Nat.card G

theorem load_pos (h : (active K U).Nonempty) :
    0 < loadAt K H U g := by
  apply div_pos _ (Nat.cast_pos.mpr Nat.card_pos)
  refine sum_pos' (fun x _ => ?_) ?_
  · unfold factorAt
    split
    · exact (saving_pos _).le
    exact le_rfl
  obtain ⟨i,hi⟩ := h
  have ht : ((active K U).filter (Touch U g K (g i))).Nonempty :=
    ⟨i,mem_filter.mpr ⟨hi,1,by simpa using mem_own U g i⟩⟩
  exact ⟨g i,mem_univ _,by rw [factorAt,ite_eq_left ht];exact saving_pos _⟩

omit [Fintype ι] in
theorem binary_divisor (h : Pad G n p) (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J)
    (P : IsPartition U g) {x : G} {i : ι} (hi : ¬ H ≤ U i) (hx : Touch U g K x i)
    (he : affineAt K H U g x) :
    8 ∣ sectionIndex (U i) J K ∨ 14 ∣ sectionIndex (U i) J K := by
  obtain ⟨k,hk',hH,h8,hf⟩ := he
  have hki : k ≠ i := fun e => hi (e ▸ hH)
  obtain ⟨r,hr⟩ := P.slice K x
  have hdis := hr.disjoint (i := ⟨k,hk'⟩) (j := ⟨i,hx⟩)
    (fun e => hki (congrArg Subtype.val e))
  have hh := eight_partner (A := (U k).subgroupOf K) h8
    (eight_active (h.minima hk hj).1 h8) (project_disjoint hdis)
  have hd := index_dvd_of_le (sup_le_sup_left (hj.affine h hk h8 hf) ((U i).subgroupOf K))
  exact hh.imp (fun hp => hp.trans hd) (fun hp => hp.trans hd)

variable [H.Normal]

set_option maxHeartbeats 900000 in
theorem level_at (h : Pad G n p) (hl : Last n p)
    (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J) (hh : H ≤ J)
    (hm : ∀ A : Subgroup H, A ≠ ⊤ → 8 ≤ A.index)
    (P : IsPartition U g) {j : ι → ℕ}
    (hd : ∀ i, 504 ^ j i * sectionIndex (U i) J K ∣ sectionIndex (U i) H K)
    (s : ℕ) (x : G) :
    density (theta n) (((active H U).filter (fun i => s < j i)).filter (Touch U g K x))
      (fun i => (U i).relIndex K) ≤ (1/504:ℚ)^(s+1) * (21/10 * rate n * factorAt K H U g x) := by
  let T := ((active H U).filter (fun i => s < j i)).filter (Touch U g K x)
  have he (i : ι) (hi : i ∈ T) : (¬H ≤ U i) ∧ s < j i ∧ Touch U g K x i := by
    simpa [T,active,and_assoc] using hi
  have hhk := hh.trans hj.1
  unfold factorAt
  split
  next ht =>
    refine hl.level _ (a := fun i => (U i).relIndex H) (b := fun i => sectionIndex (U i) J K)
      (fun i _ => (relIndex_dvd_card _ _).trans (K.card_subgroup_dvd_card.trans h.hd)) ?_
      (fun i _ => Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (fun i hi => binary_divisor h hk hj P (he i hi).1 (he i hi).2.2) ?_
    · intro i hi
      exact hm ((U i).subgroupOf H) (fun e => (he i hi).1 (relIndex_eq_one.mp (index_eq_one.mpr e)))
    intro i hi
    have hu := (Nat.mul_dvd_mul (pow_dvd_pow 504 (he i hi).2.1) (dvd_refl (sectionIndex (U i) J K))).trans (hd i)
    rw [← sectionIndex_mul (U i) hhk,mul_assoc,mul_comm (sectionIndex (U i) J K)]
    exact Nat.mul_dvd_mul dvd_rfl hu
  next ht =>
    have hz : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact ht ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun hi' => (he i hi).1 (hhk.trans hi')⟩,
        (he i hi).2.2⟩⟩
    change density (theta n) T _ ≤ _
    simp [hz,density,flag,avg_const]

end HerzogSchonheim.Exponents

