import ES7.Reverse

/-! Incoming labels on a terminal core. Columns and rows start at zero,
so a pair with coordinates (0,0) has rank one in each color. -/
noncomputable section
namespace ES7
open Finset Frame
namespace Threshold

open Classical in
def stop (p : ℕ → Prop) : ℕ := if h : ∃ n, ¬ p n then Nat.find h else 0

variable {p : ℕ → Prop} {n i : ℕ}

theorem exact_stop (no : ¬ p n) (down : ∀ i, p (i+1) → p i) :
    stop p ≤ n ∧ ∀ i, p i ↔ i < stop p := by
  classical
  have ex : ∃ j, ¬ p j := ⟨n,no⟩
  rw [stop,dite_eq_left ex]
  refine ⟨Nat.find_min' ex no,fun i => ⟨?_,fun h => not_not.mp (Nat.find_min ex h)⟩⟩
  intro hi
  by_contra! h
  apply Nat.find_spec ex
  have dec : ∀ a b, a ≤ b → p b → p a := by
    intro a b le hb
    induction le with
    | refl => exact hb
    | step _ ih => exact ih (down _ hb)
  exact dec _ _ h hi

theorem last (no : ¬ p n) (yes : p 0) (down : ∀ i, p (i+1) → p i) :
    ∃ r, r < n ∧ p r ∧ ¬ p (r+1) := by
  obtain ⟨le,iff⟩ := exact_stop no down
  have lt := (iff 0).mp yes
  exact ⟨stop p-1,by omega,(iff _).mpr (by omega),fun h => by have := (iff _).mp h; omega⟩

end Threshold

namespace Window
variable (D : Window)


theorem no_four (c : Bool) {x y : ℝ} (hx : x ∈ D.K) (hy : y ∈ D.K) (xy : x < y) :
    ¬ D.F.inc D.K c 4 x y :=
  fun h => D.bal.2 c (h.witness D.bal.1 hx hy xy).1.has

/-- Only the 24 core points are needed before the terminal cup. -/
def core (D : Window) : Finset ℝ := D.W ∪ D.K.filter (D.x < ·)
theorem core_sub : D.core ⊆ D.K := union_subset D.sub (filter_subset _ _)
theorem core_early {i : ℝ} (h : i ∈ D.core) (le : i ≤ D.x) : i ∈ D.W :=
  (mem_union.mp h).resolve_right (fun k => le.not_gt (mem_filter.mp k).2)

def hit (D : Window) (y : ℝ) (r s : ℕ) : Prop :=
  ∃ x ∈ D.W, x < y ∧ D.F.inc D.core D.c r x y ∧ D.F.inc D.core (!D.c) s x y

def col (D : Window) (y : ℝ) (r : ℕ) := Threshold.stop (D.hit y r)

theorem no_three {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ¬ D.F.inc D.core (!D.c) 3 x y := by
  intro h
  have h' : D.F.inc D.W (!D.c) 3 x y :=
    h.restrict (fun i hi ix => D.core_early hi ((ix.trans xy).le.trans (D.mx y hy)))
  exact D.no (h'.witness (Subset.trans D.sub D.bal.1) hx hy xy).1.has

theorem no_r4 {x y : ℝ} (hx : x ∈ D.core) (hy : y ∈ D.core) (xy : x < y) (c : Bool) :
    ¬ D.F.inc D.core c 4 x y :=
  fun h => D.no_four c (D.core_sub hx) (D.core_sub hy) xy (h.widen D.core_sub)

theorem col_spec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) :
    D.col y r ≤ 3 ∧ ∀ s, D.hit y r s ↔ s < D.col y r := by
  apply Threshold.exact_stop
  · rintro ⟨x,hx,xy,_,c⟩
    exact D.no_three hx hy xy c
  rintro i ⟨x,hx,xy,h,k⟩
  exact ⟨x,hx,xy,h,k.shrink⟩

theorem col_dec {y : ℝ} (hy : y ∈ D.W) (r : ℕ) : D.col y (r+1) ≤ D.col y r := by
  by_contra! h
  obtain ⟨x,hx,xy,hi,hj⟩ := (D.col_spec hy (r+1)).2 _ |>.mpr h
  exact (lt_irrefl _) (((D.col_spec hy r).2 _).mp ⟨x,hx,xy,hi.shrink,hj⟩)

theorem cell_bounds {y : ℝ} (hy : y ∈ D.W) {r s : ℕ} (h : D.hit y r s) : r < 4 ∧ s < 3 := by
  refine ⟨?_,lt_of_lt_of_le (((D.col_spec hy r).2 _).mp h) (D.col_spec hy r).1⟩
  obtain ⟨x,hx,xy,u,_⟩ := h
  have no := D.no_r4 (mem_union_left _ hx) (mem_union_left _ hy) xy D.c
  obtain ⟨le,hiff⟩ := Threshold.exact_stop (p := fun n => D.F.inc D.core D.c n x y)
    no (fun _ => inc.shrink)
  exact ((hiff _).mp u).trans_le le

theorem different_label {x y : ℝ} (hx : x ∈ D.W) (hy : y ∈ D.W) (xy : x < y) :
    ∃ r s, D.hit y r s ∧ ¬ D.hit x r s := by
  have xq := D.bal.1 (D.sub hx)
  have yq := D.bal.1 (D.sub hy)
  obtain ⟨r,_,r1,r2⟩ := Threshold.last (p := fun n => D.F.inc D.core D.c n x y)
    (D.no_r4 (mem_union_left _ hx) (mem_union_left _ hy) xy D.c) inc.zero (fun _ => inc.shrink)
  obtain ⟨s,_,s1,s2⟩ := Threshold.last (p := fun n => D.F.inc D.core (!D.c) n x y)
    (D.no_three hx hy xy) inc.zero (fun _ => inc.shrink)
  refine ⟨r,s,⟨x,hx,xy,r1,s1⟩,?_⟩
  rintro ⟨z,hz,zx,u,v⟩
  rcases turn_cases D.gp D.c (D.bal.1 (D.sub hz)) xq yq zx xy with t | t
  · exact r2 (u.next (mem_union_left _ hz) zx t)
  exact s2 (v.next (mem_union_left _ hz) zx t)

end Window
end ES7
