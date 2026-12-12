import Rota.Ends.Geometry

/-! The three remaining pairs are indexed by edges of a three-cycle. -/
namespace Rota.Ends
open Set Initial Reduction Matroid Function

abbrev Tip := Row × Bool
def endAt (o : Order) (i : Row) (b : Bool) : Tip :=
  if b then (i+1,!(o.val.testBit (i+1 : Row).val)) else (i,o.val.testBit i.val)
def pair (v : Tip → Point) (o : Order) (i : Row) : Part :=
  {v (endAt o i false),v (endAt o i true)}

theorem edge_mem (v : Tip → Point) (o : Order) (i : Row) (b : Bool) :
    v (endAt o i b) ∈ pair v o i := by cases b <;> simp [pair]

set_option maxHeartbeats 0

theorem split_edge (o z : Order) (ne : o ≠ z) (skip : Row) :
    ∃ i j k : Row, ∃ a b : Bool, i ≠ skip ∧ j ≠ k ∧
      endAt o i false = endAt z j a ∧ endAt o i true = endAt z k b := by
  exact (show ∀ o z : Order, o ≠ z → ∀ t : Row,
    ∃ i j k : Row, ∃ a b : Bool, i ≠ t ∧ j ≠ k ∧
      endAt o i false = endAt z j a ∧ endAt o i true = endAt z k b by
        decide +kernel) o z ne skip

theorem join_edge (p : Row → Bool) :
    ∃ i j k : Row, ∃ z : Order, ∃ a b : Bool, i ≠ j ∧
      endAt 0 i (p i) = endAt z k a ∧ endAt 0 j (p j) = endAt z k b := by
  let f (a b c : Bool) (i : Row) := if i = 0 then a else if i = 1 then b else c
  have t : ∀ a b c : Bool, ∃ i j k : Row, ∃ z : Order, ∃ x y : Bool, i ≠ j ∧
      endAt 0 i (f a b c i) = endAt z k x ∧ endAt 0 j (f a b c j) = endAt z k y := by
    unfold f; decide +kernel
  have e : p = f (p 0) (p 1) (p 2) := by funext i; fin_cases i <;> rfl
  rw [e]; exact t _ _ _

variable {M : Board} {K T A B D E X Y : Part} {v : Tip → Point} {o z : Order}

def Admissible (M : Board) (K T : Part) (v : Tip → Point) (o : Order) :=
  ∀ i j, i ≠ j → rk M (K ∪ (pair v o i ∪ pair v o j)) = rk M T

def Fails (M : Board) (D : Part) (v : Tip → Point) (o : Order) :=
  ∀ i, rk M (D ∪ pair v o i) = rk M D + 1

theorem pair_inside (tv : ∀ i, v i ∈ T) (o : Order) (i : Row) : pair v o i ⊆ T :=
  insert_subset_iff.mpr ⟨tv _,singleton_subset_iff.mpr (tv _)⟩

theorem lifted (d : K ⊆ D) (x : K ∪ X ⊆ T)
    (sp : rk M (K ∪ X) = rk M T) : rk M (D ∪ X) = rk M (D ∪ T) := by
  have eq := same_span x sp.ge
  have e : D ∪ (K ∪ X) = D ∪ X := by grind
  rw [← right_cl M D T,← eq,right_cl,e]

theorem add_two (M : Board) (X : Part) (x y : Point) :
    rk M (X ∪ {x,y}) ≤ rk M X + 2 := by
  have h : ({x,y} : Part).encard ≤ 2 :=
    (encard_insert_le _ _).trans (by rw [encard_singleton]; exact le_rfl)
  rw [← Nat.cast_le (α := ℕ∞),Nat.cast_add,cast_rk,cast_rk]
  exact (M.eRk_union_le_eRk_add_encard _ _).trans (add_le_add_right h _)

variable (f : Interval M K T A B) (tv : ∀ i, v i ∈ T) (d : Projection M K T A B D)
include f tv d

omit tv in
theorem nonloop (fail : Fails M D v o) (i) :
    ∃ b, v (endAt o i b) ∉ A ∩ B := by
  by_contra! h
  have sub : pair v o i ⊆ A ∩ B := insert_subset_iff.mpr
    ⟨h false,singleton_subset_iff.mpr (h true)⟩
  rw [← loops f d] at sub
  have a := fail i
  rw [union_eq_self_of_subset_right (sub.trans inter_subset_left)] at a
  omega

theorem different (adm : Admissible M K T v o) (fail : Fails M D v o)
    {i j : Row} (ij : i ≠ j) {x y : Point}
    (xi : x ∈ pair v o i) (yj : y ∈ pair v o j) (nx : x ∉ A ∩ B) (ny : y ∉ A ∩ B) :
    rk M D + 1 < rk M (D ∪ {x,y}) := by
  let U := M.closure (D ∪ pair v o i)
  let V := M.closure (D ∪ pair v o j)
  have xu : x ∈ U := f.input.inside _ (.inr xi)
  have yv : y ∈ V := f.input.inside _ (.inr yj)
  have du : D ⊆ U := subset_union_left.trans (f.input.inside _)
  have dv : D ⊆ V := subset_union_left.trans (f.input.inside _)
  have tu : rk M U = rk M D + 1 := (rk_cl _ _).trans (fail _)
  have tv' : rk M V = rk M D + 1 := (rk_cl _ _).trans (fail _)
  have both : rk M (U ∪ V) = rk M D + 2 := by
    unfold U V
    rw [left_cl,right_cl,← union_union_distrib_left,
      lifted d.kd (union_subset f.ck
        (union_subset (pair_inside tv _ _) (pair_inside tv _ _))) (adm _ _ ij),d.rt]
  have meet : U ∩ V = D := meet_eq f.input d.cd du dv (by omega)
  have xout : x ∉ D := fun dx => nx ((loops f d) ▸ (show x ∈ D ∩ T from
    ⟨dx,pair_inside tv _ _ xi⟩))
  have yo : y ∉ U := by
    intro yu
    have dy : y ∈ D := meet ▸ (show y ∈ U ∩ V from ⟨yu,yv⟩)
    exact ny ((loops f d) ▸ (show y ∈ D ∩ T from ⟨dy,pair_inside tv _ _ yj⟩))
  have gx := strict (Y := {x}) f.input d.cd (by simpa using xout)
  have sp := same_span (M := M) (union_subset du (singleton_subset_iff.mpr xu)) (by omega)
  have more := strict (X := U) (Y := {y}) f.input (M.closure_closure _) (by simpa using yo)
  rw [← tu,← show D ∪ {x} ∪ {y} = D ∪ ({x,y} : Part) by grind,
    ← left_cl M (D ∪ {x}),sp,left_cl]
  exact more

omit tv d in
theorem only_one (adm : Admissible M K T v o) (sm : rk M (A ∩ B) < rk M K + 2) :
    ∃ skip, ∀ i : Row, i ≠ skip → ∀ b, v (endAt o i b) ∉ A ∩ B := by
  by_cases hit : ∃ i b, v (endAt o i b) ∈ A ∩ B
  · obtain ⟨i,b,hi⟩ := hit
    refine ⟨i,fun j ne c hj => ?_⟩
    let x := v (endAt o i (!b))
    let y := v (endAt o j (!c))
    have sub : K ∪ (pair v o i ∪ pair v o j) ⊆ A ∩ B ∪ {x,y} := by
      have ka := f.ka
      have kb := f.kb
      unfold x y pair
      cases b <;> cases c <;> simp only [Bool.not_true,Bool.not_false] <;> grind
    have le := (rk_mono M sub).trans (add_two M _ _ _)
    rw [adm _ _ ne.symm,f.rt] at le
    omega
  push Not at hit
  exact ⟨0,fun i _ => hit i⟩

end Rota.Ends
