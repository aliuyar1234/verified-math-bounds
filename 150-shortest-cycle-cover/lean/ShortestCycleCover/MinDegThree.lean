import ShortestCycleCover.EarCover

namespace ShortestCycleCover.MinDeg

/-- At a vertex of a rooted expansion forest its parent edge is absent,
    internal to its pentagon, or a spoke. -/
inductive ParentEdge | root | internal | spoke
  deriving DecidableEq

theorem assigned_count (ports : List ParentEdge) :
    ports.count .internal + ports.count .spoke ≤ ports.length := by
  induction ports with
  | nil => decide
  | cons a xs ih => cases a <;> simp <;> omega

theorem pentagon_capacity (parent : Fin 5 → ParentEdge) :
    let ports := (List.finRange 5).map parent
    ports.count .internal + ports.count .spoke ≤ 5 := by
  apply Nat.le_trans (assigned_count _); simp

/-- Each child is incident with exactly one parent edge in this representation.
    The input vertices may have arbitrarily many children. -/
inductive RootedTree (α : Type) where
  | leaf (v : α)
  | attach (rootPart branch : RootedTree α)

def RootedTree.root : RootedTree α → α
  | .leaf v => v
  | .attach t _ => t.root

def RootedTree.vertices : RootedTree α → List α
  | .leaf v => [v]
  | .attach t u => t.vertices ++ u.vertices

def RootedTree.assigned : RootedTree α → List α
  | .leaf _ => []
  | .attach t u => t.assigned ++ (u.root :: u.assigned)

theorem RootedTree.ownership (t : RootedTree α) :
    (t.root :: t.assigned) = t.vertices := by
  induction t with
  | leaf => rfl
  | attach t u ht hu =>
    change (t.root :: t.assigned) ++ (u.root :: u.assigned) = _
    rw [ht, hu]; rfl

theorem RootedTree.distinct_children {t : RootedTree α} (h : t.vertices.Nodup) :
    t.assigned.Nodup := by rw [← t.ownership] at h; exact (List.nodup_cons.mp h).2

structure MergedGroup where
  k : Nat
  selected : Nat
  marked : Nat
  lost : Nat
  nontrivial : 2 ≤ k
  hasPentagon : 1 ≤ selected
  part : selected ≤ k
  owners : marked ≤ 5 * selected
  endpoints : selected = k → 2 * marked ≤ 5 * k
  discounts : lost ≤ 2 * (k - selected)

theorem group_rank (g : MergedGroup) : g.marked ≤ 5*(g.k-1) := by
  have := g.nontrivial
  by_cases h : g.selected = g.k
  · have := g.endpoints h; omega
  · have := g.owners; have := g.part; omega

theorem group_saving (g : MergedGroup) : g.lost + (g.k-1) ≤ 3*(g.k-1) := by
  have := g.hasPentagon; have := g.discounts; omega

theorem rank_and_saving (gs : List MergedGroup) :
    (gs.map MergedGroup.marked).sum ≤ 5*(gs.map (fun g => g.k-1)).sum ∧
    (gs.map MergedGroup.lost).sum + (gs.map (fun g => g.k-1)).sum ≤
      3*(gs.map (fun g => g.k-1)).sum := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have := group_rank g; have := group_saving g
    simp only [List.map_cons, List.sum_cons]; constructor <;> omega

def hasInternal (i : Nat) : Rat := if i=0 then 0 else 1

theorem endpoint_saving (i x : Nat) (π : Rat) (capacity : i+x ≤ 5)
    (lo : 0 ≤ π) (hi : π ≤ 1/6) :
    ((i:Rat)+x)/45 ≤ (2/3)*(1/6-π+π*(hasInternal i + (x:Rat)/5)) := by
  have hc : (i:Rat)+x ≤ 5 := by exact_mod_cast capacity
  have hx : 0 ≤ (x:Rat) := by exact_mod_cast Nat.zero_le x
  by_cases zero : i=0
  · subst i
    have nonneg : 0 ≤ (1/6-π)*(5-(x:Rat)) :=
      Rat.mul_nonneg (by grind) (by grind)
    simp only [hasInternal, ↓reduceIte] at *
    grind
  · have nonneg := Rat.mul_nonneg lo hx
    simp only [hasInternal, zero, ↓reduceIte]
    grind

structure Pentagon where
  i : Nat
  x : Nat
  capacity : i+x ≤ 5
  π : Rat
  lo : 0 ≤ π
  hi : π ≤ 1/6

def Pentagon.saving (P : Pentagon) : Rat :=
  (2/3)*(1/6-P.π+P.π*(hasInternal P.i + (P.x:Rat)/5))

theorem dummy_saving (ps : List Pentagon) (u s : Rat)
    (ownership : s ≤ u + total ps (fun P => (P.i:Rat)+P.x)) :
    s/45 ≤ u/45 + total ps Pentagon.saving := by
  have h : total ps (fun P => (1/45)*((P.i:Rat)+P.x)) ≤ total ps Pentagon.saving := by
    apply total_mono
    intro P _
    have := endpoint_saving P.i P.x P.π P.capacity P.lo P.hi
    unfold Pentagon.saving; grind
  rw [total_scale] at h
  grind

/-- Charges of the projected A/B mixture before the pentagon savings. -/
theorem projection (L m n₂ s h extra : Rat)
    (expansion : h=m-n₂+s) (saved : s/45 ≤ extra)
    (cost : L ≤ 212*h/135 - (s + (1/3)*(s/3)) - extra +
      ((1/3)*(8/3)+(2/3)*2)*n₂) :
    L ≤ (212*m+88*n₂+59*s)/135 := by grind

theorem combined (L m n₂ s : Rat)
    (A : L ≤ (29*m+n₂)/18-s/6-1/2) (B : L ≤ (212*m+88*n₂+59*s)/135) :
    L ≤ (2347*m+323*n₂)/1467-59/163 := by grind

theorem weights (m n₂ s : Rat) :
    (118/163)*((29*m+n₂)/18-s/6-1/2) +
      (45/163)*((212*m+88*n₂+59*s)/135) =
    (2347*m+323*n₂)/1467-59/163 := by grind

theorem components (xs : List α) (len edges surplus : α → Rat)
    (A : ∀ x ∈ xs, len x ≤ 29*edges x/18-surplus x/6-1/2)
    (B : ∀ x ∈ xs, len x ≤ (212*edges x+59*surplus x)/135) :
    total xs len ≤ (2347/1467)*total xs edges - (59/163)*(xs.length:Rat) := by
  have h : total xs len ≤ total xs (fun x => (2347/1467)*edges x + (-(59/163))) := by
    apply total_mono
    intro x hx
    have a := A x hx; have b := B x hx
    grind
  rw [total_add, total_scale, total_const] at h
  grind

theorem below_eight_fifths : (8/5 : Rat)-2347/1467 = 1/7335 ∧
    (2347/1467 : Rat) < 8/5 := by grind

/-- The two projected covers are bounded separately. Their displayed costs are
    proof obligations for the graph construction, not published inputs. -/
theorem projection_from_covers (ps : List Pentagon) (L m n₂ s h u A B : Rat)
    (expansion : h=m-n₂+s) (vertices : 2*h/3=5*(ps.length:Rat)+u)
    (ownership : s ≤ u+total ps (fun P => (P.i:Rat)+P.x))
    (figure : (A+2*B)/3 ≤ 14*h/9+(2/3)*total ps Pentagon.π)
    (coverA : L ≤ A-s-s/3-2*total ps (fun P => P.π*hasInternal P.i)+(8/3)*n₂)
    (coverB : L ≤ B-s-total ps (fun P => P.π*(P.x:Rat))/5+2*n₂) :
    L ≤ (212*m+88*n₂+59*s)/135 := by
  have eq (P : Pentagon) : P.saving = 1/9 + (-2/3)*P.π +
      (2/3)*(P.π*hasInternal P.i) + (2/15)*(P.π*(P.x:Rat)) := by
    unfold Pentagon.saving; grind
  have hsave := dummy_saving ps u s ownership
  rw [funext eq] at hsave
  simp only [total_add,total_scale,total_const] at hsave
  grind

end ShortestCycleCover.MinDeg
