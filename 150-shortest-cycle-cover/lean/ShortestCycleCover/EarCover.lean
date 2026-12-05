import ShortestCycleCover.Graph

namespace ShortestCycleCover.Ear

/-- Adding a positive-length ear introduces precisely its internal vertices. -/
theorem ear_count (ls : List Nat) (pos : ∀ l ∈ ls, 1 ≤ l) :
    ls.sum = (ls.map (· - 1)).sum + ls.length := by
  induction ls with
  | nil => rfl
  | cons a xs ih =>
    have ha := pos a (by simp)
    have ht := ih (fun x hx => pos x (by simp [hx]))
    simp only [List.sum_cons, List.map_cons, List.length_cons]; omega

theorem ear_identity (ls : List Nat) (n d k : Nat) (pos : ∀ l ∈ ls, 1 ≤ l)
    (vertices : n = d + k + (ls.map (· - 1)).sum) :
    (ls.length : Int) = (ls.sum : Int) - (n - (d : Int)) + k := by
  have := ear_count ls pos
  omega

def residue (l : Nat) := 1 + (l-1)%4

theorem residue_bound {l : Nat} (h : 1 ≤ l) : 6 ≤ 5 * residue l + l%2 := by
  unfold residue; omega

theorem sum_residues (ls : List Nat) (pos : ∀ l ∈ ls, 1 ≤ l) :
    6 * ls.length ≤ 5 * (ls.map residue).sum + (ls.map (· % 2)).sum := by
  induction ls with
  | nil => decide
  | cons a xs ih =>
    have ha := residue_bound (pos a (by simp))
    have ht := ih (fun x hx => pos x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem rounding (ls : List Nat) (pos : ∀ l ∈ ls, 1 ≤ l) :
    4 * (ls.map (fun l => (l-1)/4)).sum + (ls.map residue).sum = ls.sum ∧
    2 * (ls.map (· / 2)).sum + (ls.map (· % 2)).sum = ls.sum := by
  induction ls with
  | nil => decide
  | cons a xs ih =>
    have ha := pos a (by simp)
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => pos x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, residue] at *
    constructor <;> omega

/-- The factor, outside-vertex and forest counts for a single matching. -/
theorem combine (L m n f d k r u o : Rat)
    (count : r = f - (n-d) + k) (roundingSaving : 6*r ≤ 5*u+o)
    (A : 2*L ≤ 4*m-f-u) (B : 2*L ≤ 2*m+6*k+2*d-6+f-o) :
    L ≤ (11/6)*m + (-5/6)*f + (1/2)*n + (-1/3)*d - 1/2 := by grind

theorem combine_ears (L m n d k : Nat) (ls : List Nat)
    (pos : ∀ l ∈ ls, 1 ≤ l) (vertices : n = d + k + (ls.map (· - 1)).sum)
    (A : L + ls.sum ≤ 2*m + 2*(ls.map (fun l => (l-1)/4)).sum)
    (B : L + 3 ≤ m + 3*k + d + (ls.map (· / 2)).sum) :
    (L : Rat) ≤ (11/6)*m + (-5/6)*ls.sum + (1/2)*n + (-1/3)*d - 1/2 := by
  have he := ear_count ls pos
  have hs := sum_residues ls pos
  obtain ⟨hq,hr⟩ := rounding ls pos
  have hi : 6*L + 5*ls.sum + 2*d + 3 ≤ 11*m + 3*n := by omega
  have hc : ((6*L + 5*ls.sum + 2*d + 3 : Nat) : Rat) ≤ ((11*m + 3*n : Nat) : Rat) := by
    exact_mod_cast hi
  push_cast at hc
  grind

/-- The expectations of both observables are used with the same distribution. -/
theorem matching_average (D : Distribution α) (f d : α → Rat) (L m n n₂ s : Rat)
    (handshake : 3*n = 2*m+n₂-s) (ef : D.mean f = 2*m/3) (ed : D.mean d = n₂/3)
    (perMatching : ∀ x ∈ D.outcomes,
      L ≤ (11/6)*m + (-5/6)*f x + (1/2)*n + (-1/3)*d x + (-(1/2))) :
    L ≤ (29*m+n₂)/18-s/6-1/2 := by
  have h := D.mono perMatching
  simp only [Distribution.const, Distribution.add, Distribution.scale, ef, ed] at h
  grind

end ShortestCycleCover.Ear
