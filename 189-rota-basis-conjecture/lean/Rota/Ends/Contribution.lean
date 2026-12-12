import Rota.Ends.Choose

namespace Rota.Ends
open Set Initial Reduction Matroid Function

def Contribution (M : Board) (K T : Part) (s : Color → Part) :=
  ∀ X : Part, 3 * rk M (X ∪ T) + 2 * rk M (X ∪ K) ≤ ∑ j, rk M (X ∪ K ∪ s j)

def blocks (U V : Part) (v : Tip → Point) (o : Order) :=
  Split.five U V (pair v o 0) (pair v o 1) (pair v o 2)

theorem split_sum (a : Color → Nat) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + a 4))) := by simp [Fin.sum_univ_succ]

theorem arithmetic (d t a b x y z : Nat)
    (lo : d ≤ t) (hi : t ≤ d+4) (ha : d ≤ a) (hb : d ≤ b)
    (hx : d ≤ x) (hy : d ≤ y) (hz : d ≤ z)
    (at' : t ≤ a+1) (bt : t ≤ b+1) (xt : t ≤ x+2) (_yt : t ≤ y+2) (zt : t ≤ z+2)
    (ab : d+t ≤ a+b) (xy : d+t ≤ x+y) (xz : d+t ≤ x+z) (yz : d+t ≤ y+z)
    (bad : ¬ 3*t+2*d ≤ a+(b+(x+(y+z)))) :
    t = d+2 ∧ a = d+1 ∧ b = d+1 ∧ x = d+1 ∧ y = d+1 ∧ z = d+1 := by
  omega

variable {M : Board} {K T U V A B D X Y : Part} {v : Tip → Point} {o : Order}

theorem deficiency (k : K ⊆ D) (s : K ∪ X ⊆ T) (hi : rk M T ≤ rk M (K ∪ X) + n) :
    rk M (D ∪ T) ≤ rk M (D ∪ X) + n := by
  have sub : K ∪ X ⊆ (D ∪ X) ∩ T := subset_inter (union_subset_union_left X k) s
  have m := submod M (D ∪ X) T
  have eq : D ∪ X ∪ T = D ∪ T := by grind
  rw [eq] at m
  have le := rk_mono M sub
  omega

theorem joined (k : K ⊆ D) (s : K ∪ (X ∪ Y) ⊆ T) (sp : rk M (K ∪ (X ∪ Y)) = rk M T) :
    rk M D + rk M (D ∪ T) ≤ rk M (D ∪ X) + rk M (D ∪ Y) := by
  have m := together M D X Y
  rwa [lifted k s sp] at m

theorem contribution (f : Interval M K T A B) (tv : ∀ i, v i ∈ T)
    (a : A = M.closure (K ∪ U)) (b : B = M.closure (K ∪ V))
    (adm : Admissible M K T v o) (safe : Safe M K T A B v o) :
    Contribution M K T (blocks U V v o) := by
  intro X
  let D := M.closure (X ∪ K)
  have kd : K ⊆ D := subset_union_right.trans (f.input.inside _)
  have cd : M.closure D = D := M.closure_closure _
  have top : rk M (D ∪ T) = rk M (X ∪ T) := by
    rw [left_cl,union_assoc,union_eq_self_of_subset_left f.ck]
  have low : rk M D = rk M (X ∪ K) := rk_cl _ _
  have tr (C W : Part) (e : C = M.closure (K ∪ W)) :
      rk M (D ∪ C) = rk M (X ∪ K ∪ W) := by
    rw [e,left_cl,right_cl,show X ∪ K ∪ (K ∪ W) = X ∪ K ∪ W by grind]
  have sub (i) := pair_inside tv o i
  have le (i) : rk M (D ∪ T) ≤ rk M (D ∪ pair v o i) + 2 := by
    apply deficiency kd (union_subset f.ck (sub i))
    have ne : ∀ j : Row, j ≠ j+1 := by decide
    rw [← adm i (i+1) (ne i),← union_assoc]; exact add_two M _ _ _
  have bound (i j) (ne : i ≠ j) := joined kd
    (union_subset f.ck (union_subset (sub i) (sub j))) (adm i j ne)
  have up : rk M (D ∪ T) ≤ rk M D + 4 := by
    have q := submod M D T
    have lo := rk_mono M (subset_inter kd f.ck)
    rw [f.rt] at q; omega
  have atr : rk M (D ∪ T) ≤ rk M (D ∪ A) + 1 := by
    apply deficiency kd (union_subset f.ck f.at')
    rw [union_eq_self_of_subset_left f.ka,f.ra,f.rt]
  have btr : rk M (D ∪ T) ≤ rk M (D ∪ B) + 1 := by
    apply deficiency kd (union_subset f.ck f.bt)
    rw [union_eq_self_of_subset_left f.kb,f.rb,f.rt]
  have sp := joined kd (union_subset f.ck (union_subset f.at' f.bt))
    (show rk M (K ∪ (A ∪ B)) = rk M T by
      rw [union_eq_self_of_subset_left (f.ka.trans subset_union_left),f.span])
  have mono (W : Part) := rk_mono M (subset_union_left (s := D) (t := W))
  rw [split_sum,← top,← low]
  change 3 * rk M (D ∪ T) + 2 * rk M D ≤ rk M (X ∪ K ∪ U) + (rk M (X ∪ K ∪ V) +
    (rk M (X ∪ K ∪ pair v o 0) + (rk M (X ∪ K ∪ pair v o 1) + rk M (X ∪ K ∪ pair v o 2))))
  rw [← tr A U a,← tr B V b,← left_cl M (X ∪ K) (pair v o 0),
    ← left_cl M (X ∪ K) (pair v o 1),← left_cl M (X ∪ K) (pair v o 2)]
  by_contra bad
  obtain ⟨rt,ra,rb,h0,h1,h2⟩ := arithmetic _ _ _ _ _ _ _ (mono _) up (mono A) (mono B)
    (mono _) (mono _) (mono _) atr btr (le 0) (le 1) (le 2) sp
    (bound 0 1 (by decide)) (bound 0 2 (by decide)) (bound 1 2 (by decide)) bad
  apply safe D ⟨kd,cd,rt,ra,rb⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  exact h2

end Rota.Ends
