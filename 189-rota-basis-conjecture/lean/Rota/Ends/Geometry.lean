import Rota.Sparse
import Rota.Ends.Schedule

/-! Two hyperplanes in a rank-four interval. A failure projects both
hyperplanes to distinct points and has the same loops on the interval. -/
namespace Rota.Ends
open Set Initial Reduction Matroid

abbrev Part := Set Point

variable {M : Board} {A B C D E K T X Y : Part}

theorem submod (M : Board) (A B : Part) :
    rk M (A ∩ B) + rk M (A ∪ B) ≤ rk M A + rk M B := by
  rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,Nat.cast_add,cast_rk,cast_rk,cast_rk,cast_rk]
  exact M.eRk_inter_add_eRk_union_le A B

theorem upper (h : Input M) (X : Part) : rk M X ≤ 5 := by
  rw [← Nat.cast_le (α := ℕ∞),cast_rk]
  exact (M.eRk_le_eRank _).trans h.1.le

theorem left_cl (M : Board) (X Y : Part) : rk M (M.closure X ∪ Y) = rk M (X ∪ Y) := by
  rw [rk,rk,M.eRk_union_closure_left_eq]

theorem right_cl (M : Board) (X Y : Part) : rk M (X ∪ M.closure Y) = rk M (X ∪ Y) := by
  rw [rk,rk,M.eRk_union_closure_right_eq]

theorem inside_of_rank (h : Input M) (cl : M.closure X = X) (le : rk M (X ∪ Y) ≤ rk M X) :
    Y ⊆ X := by
  have a := (subset_union_right (s := X) (t := Y)).trans (h.inside _)
  rwa [← same_span subset_union_left le,cl] at a

theorem strict (h : Input M) (cl : M.closure X = X) (no : ¬ Y ⊆ X) :
    rk M X < rk M (X ∪ Y) :=
  lt_of_not_ge (fun le => no (inside_of_rank h cl le))

theorem meet_eq (h : Input M) (cl : M.closure X = X)
    (a : X ⊆ A) (b : X ⊆ B) (le : rk M A + rk M B ≤ rk M X + rk M (A ∪ B)) :
    A ∩ B = X := by
  have m := submod M A B
  have sub := subset_inter a b
  have eq := same_span sub (show rk M (A ∩ B) ≤ rk M X by omega)
  exact Subset.antisymm (by have z := h.inside (A ∩ B); rwa [← eq,cl] at z) sub

theorem together (M : Board) (D A B : Part) :
    rk M D + rk M (D ∪ (A ∪ B)) ≤ rk M (D ∪ A) + rk M (D ∪ B) := by
  have m := submod M (D ∪ A) (D ∪ B)
  rw [← union_union_distrib_left] at m
  exact (Nat.add_le_add_right (rk_mono M (subset_inter subset_union_left subset_union_left)) _).trans m

structure Interval (M : Board) (K T A B : Part) : Prop where
  input : Input M
  ck : K ⊆ T
  ca : M.closure A = A
  cb : M.closure B = B
  ct : M.closure T = T
  ka : K ⊆ A
  kb : K ⊆ B
  at' : A ⊆ T
  bt : B ⊆ T
  rt : rk M T = rk M K + 4
  ra : rk M A = rk M K + 3
  rb : rk M B = rk M K + 3
  span : rk M (A ∪ B) = rk M T
  many : 12 ≤ T.ncard

structure Projection (M : Board) (K T A B D : Part) : Prop where
  kd : K ⊆ D
  cd : M.closure D = D
  rt : rk M (D ∪ T) = rk M D + 2
  ra : rk M (D ∪ A) = rk M D + 1
  rb : rk M (D ∪ B) = rk M D + 1

variable (f : Interval M K T A B) (d : Projection M K T A B D)
include f d

theorem slice {C : Part} (cl : M.closure C = C) (ct : C ⊆ T)
    (rc : rk M C = rk M K + 3) (proj : rk M (D ∪ C) = rk M D + 1) :
    M.closure (D ∪ C) ∩ T = C := by
  apply meet_eq f.input cl (subset_union_right.trans (f.input.inside _)) ct
  have le := rk_mono M (union_subset_union_left T (subset_union_left.trans (f.input.inside (D ∪ C))))
  rw [rk_cl,proj,f.rt]
  have := d.rt
  omega

theorem planes : M.closure (D ∪ A) ∩ M.closure (D ∪ B) = D := by
  apply meet_eq f.input d.cd (subset_union_left.trans (f.input.inside _))
    (subset_union_left.trans (f.input.inside _))
  have sp := same_span (union_subset f.at' f.bt) f.span.ge
  rw [rk_cl,rk_cl,left_cl,right_cl,← union_union_distrib_left,← right_cl M D (A ∪ B),sp,
    right_cl,d.rt,d.ra,d.rb]
  omega

theorem loops : D ∩ T = A ∩ B := by
  have ax := slice f d f.ca f.at' f.ra d.ra
  have bx := slice f d f.cb f.bt f.rb d.rb
  have eq := planes f d
  have x := f.input.inside (D ∪ A)
  have y := f.input.inside (D ∪ B)
  have a := f.at'
  have b := f.bt
  grind

theorem small_meet (sm : rk M (A ∩ B) < rk M K + 2) : 2 ≤ (D \ T).ncard := by
  have lower : rk M K + 2 ≤ rk M D := by
    have le := rk_mono M (subset_union_right (s := D) (t := T))
    rw [d.rt,f.rt] at le
    omega
  have more : rk M K + 2 < rk M D := by
    by_contra! h
    have le := rk_mono M (subset_union_right (s := D) (t := A))
    have co : D ⊆ A := by
      have m := inside_of_rank (Y := D) f.input f.ca (by rw [union_comm,d.ra,f.ra]; omega)
      exact m
    rw [← loops f d,inter_eq_self_of_subset_left (co.trans f.at')] at sm
    omega
  have ub : rk M D ≤ rk M (D ∩ T) + (D \ T).ncard := by
    rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,cast_rk,cast_rk,(Set.toFinite _).cast_ncard_eq]
    have m := M.eRk_union_le_eRk_add_encard (D ∩ T) (D \ T)
    rwa [inter_union_sdiff] at m
  rw [loops f d] at ub
  omega

theorem fixed_rank (big : rk M K + 2 ≤ rk M (A ∩ B)) (xt : X ⊆ T) :
    rk M (D ∪ X) + rk M (A ∩ B) = rk M D + rk M ((A ∩ B) ∪ X) := by
  have rt : (A ∩ B) ⊆ T := inter_subset_left.trans f.at'
  have rd : (A ∩ B) ⊆ D := by rw [← loops f d]; exact inter_subset_left
  have le := submod M D ((A ∩ B) ∪ X)
  have mx := rk_mono M (subset_inter rd (subset_union_left (s := A ∩ B) (t := X)))
  have eq : D ∪ (A ∩ B ∪ X) = D ∪ X := by grind
  rw [eq] at le
  have m := submod M (D ∪ X) T
  have ub := rk_mono M (show (A ∩ B) ∪ X ⊆ (D ∪ X) ∩ T by grind)
  rw [union_assoc,union_eq_self_of_subset_left xt,d.rt,f.rt] at m
  omega

theorem unique_outside (e : Projection M K T A B E) {x : Point}
    (dx : x ∈ D \ T) (ex : x ∈ E \ T) : D = E := by
  have plane (C : Part) (cl : M.closure C = C) (ct : C ⊆ T) (rc : rk M C = rk M K + 3)
      (Z : Part) (zx : x ∈ Z) (rz : rk M (Z ∪ C) = rk M Z + 1)
      (zt : rk M (Z ∪ T) = rk M Z + 2) :
      M.closure (Z ∪ C) = M.closure (C ∪ {x}) := by
    symm
    apply same_span (union_subset subset_union_right (singleton_subset_iff.mpr (Or.inl zx)))
    have more := strict (Y := {x}) f.input cl (fun sub => dx.2 (ct (sub (mem_singleton x))))
    have ub := upper f.input (Z ∪ T)
    have out := strict (Y := {x}) f.input f.ct (fun sub => dx.2 (sub (mem_singleton x)))
    have bound := upper f.input (T ∪ {x})
    have rt := f.rt
    omega
  rw [← planes f d,← planes f e,plane A f.ca f.at' f.ra D dx.1 d.ra d.rt,
    plane A f.ca f.at' f.ra E ex.1 e.ra e.rt,plane B f.cb f.bt f.rb D dx.1 d.rb d.rt,
    plane B f.cb f.bt f.rb E ex.1 e.rb e.rt]

end Rota.Ends
