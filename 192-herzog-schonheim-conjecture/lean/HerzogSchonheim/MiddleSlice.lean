module

public import HerzogSchonheim.MiddleResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Counting the uncovered fraction against the marked family -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*}
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

variable {S D : Finset ι}

omit [Finite G] in
theorem mass_split (U : ι → Subgroup G) (h : D ⊆ S) :
    mass U S = mass U D + mass U (S \ D) := by
  rw [mass,mass,mass,add_comm,sum_sdiff h]

theorem restrict_packing [Fintype ι] {δ : Type*} (e : δ → ι) (he : Function.Injective e)
    (h : Last n p)
    (hl : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : ∀ A : Subgroup G, A.index = 7 → ¬A.Normal) (ht : NoPureTen G)
    (P : IsPartition U g) (hp : ∀ i, U (e i) ≠ ⊤)
    (hd : ∀ i, ∀ q : ℕ, q.Prime → q ∣ (U (e i)).normalCore.index → q ∈ [2,3,5,7]) :
    Packing n p (fun i => U (e i)) (fun i => g (e i)) (mass U (marked U)) := by
  refine ⟨h,hl,hn,ht,hp,hd,fun {_ _} h => P.disjoint (he.ne h),?_,?_,?_⟩
  · exact sum_nonneg fun _ _ => by positivity
  · exact fun i hi => mark_mass P hl (i := e i) hi
  exact fun i j t hi hj ht => P.marked_pair (t := t) hl (i := e i) (j := e j) hi hj ht

set_option maxHeartbeats 500000 in
theorem slice_price (h : Last n p)
    (hl : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : ∀ A : Subgroup G, A.index = 7 → ¬A.Normal) (ht : NoPureTen G)
    (P : PartitionOn S U g) (hs : D ⊆ S) (hp : ∀ i ∈ D, U i ≠ ⊤)
    (hd : ∀ i ∈ D, ∀ q : ℕ, q.Prime → q ∣ (U i).normalCore.index → q ∈ [2,3,5,7]) :
    let M := D.filter (fun i => Mark (U i))
    let a := ∃ i ∈ D, (U i).index = 8 ∧ HasSevenFactor (U i)
    density (theta n) D (fun i => (U i).index) + 3/4 * density (theta n) M (fun i => (U i).index) +
      83/1000 * (8/35) * saving a ≤
      6/35 * (mass U D + 3/4 * mass U M + (1+3/4)*mass U (S \ D)) := by
  intro M a
  let V (i : D) := U i.val
  let b := mass U (S.filter fun i => Mark (U i))
  have pp := P.onSubtype
  have he : b = mass (fun i : S => U i.val) (univ.filter fun i => Mark (U i.val)) := by
    unfold b mass
    rw [sum_filter,sum_filter,← S.sum_attach]
    rfl
  have W : Packing n p V (fun i => g i.val) b := by
    let e : D → S := fun i => ⟨i.val,hs i.property⟩
    have hi : Function.Injective e := by
      intro i j h
      exact Subtype.ext (congrArg (fun z : S => z.val) h)
    rw [he]
    exact restrict_packing e hi h hl hn ht pp (fun i => hp _ i.property) (fun i => hd _ i.property)
  have hb : b ≤ mass U M + mass U (S \ D) := by
    have hu : S.filter (fun i => Mark (U i)) ⊆ M ∪ (S \ D) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      by_cases h : i ∈ D
      · exact mem_union_left _ (mem_filter.mpr ⟨h,h2⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨h1,h⟩)
    have hdis : Disjoint M (S \ D) := Finset.disjoint_left.mpr
      fun _ h h' => (mem_sdiff.mp h').2 (mem_filter.mp h).1
    unfold b mass
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
  have hc : mass U D + mass U (S \ D) = 1 := by
    rw [← mass_split U hs,mass,← S.sum_attach]
    exact pp.mass
  have hv := W.price
  have ha : (∃ i : D, (V i).index = 8 ∧ HasSevenFactor (V i)) ↔ a := by simp [V,a,and_left_comm]
  have hi : indices V univ = indices U D := by ext;simp [indices,V]
  have hj : indices V (marked V) = indices U M := by
    ext d
    simp [V,marked,indices,M,and_assoc,and_left_comm]
  dsimp only at hv
  rw [hi,hj,ha] at hv
  have hd' (T : Finset ι) : density (theta n) (indices U T) id =
      density (theta n) T (fun i => (U i).index) := by
    simp only [indices,density,mem_image,exists_exists_and_eq_and,id_eq]
  rw [hd',hd'] at hv
  linarith only [hv,hc,hb]

end HerzogSchonheim.Exponents.Middle

