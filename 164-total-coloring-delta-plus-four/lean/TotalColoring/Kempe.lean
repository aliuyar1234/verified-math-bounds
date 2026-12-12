module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Alternating paths for Vizing's theorem

Two colors in a proper edge coloring give a symmetric relation of degree at
most two. A component with a specified endpoint cannot have two further
endpoints. We prove this using non-backtracking walks, then interchange
the two colors on all components not containing the fan center.
-/

@[expose] public section
namespace TotalColoring.Vizing
open Relation
open scoped Classical

variable {V K : Type*}

structure Proper (E : V → V → Prop) (c : V → V → K) : Prop where
  symm : ∀ a b, c a b = c b a
  uniq : ∀ ⦃a b d⦄, E a b → E a d → c a b = c a d → b = d

def Missing (E : V → V → Prop) (c : V → V → K) (x : V) (i : K) : Prop :=
  ∀ ⦃y⦄, E x y → c x y ≠ i

private def End (R : V → V → Prop) (a : V) :=
  ∀ ⦃b c⦄, R a b → R a c → b = c

private def Two (R : V → V → Prop) :=
  ∀ ⦃a b c d⦄, R a b → R a c → R a d → b ≠ c → d = b ∨ d = c

/-- A nonempty walk from u whose last step is x to y, without immediately
retracing any step. -/
private inductive Walk (R : V → V → Prop) (u : V) : V → V → Prop
  | start {y} (e : R u y) : Walk R u u y
  | step {x y z} (w : Walk R u x y) (e : R y z) (ne : x ≠ z) : Walk R u y z

variable {R : V → V → Prop} {u x y : V}

private theorem toWalk (reach : ReflTransGen R u y) :
    y = u ∨ ∃ x, Walk R u x y := by
  induction reach with
  | refl => exact .inl rfl
  | @tail a b _ e ih =>
    rcases ih with h | ⟨z, w⟩
    · subst a
      exact .inr ⟨u, .start e⟩
    · by_cases eq : z = b
      · subst b
        cases w with
        | start => exact .inl rfl
        | step v _ _ => exact .inr ⟨_, v⟩
      · exact .inr ⟨a, .step w e eq⟩

/-- Starting at an endpoint, a walk exhausts every neighbor at every
vertex already left. Only its last vertex can still have an unused neighbor. -/
private theorem saturated (symm : ∀ ⦃a b⦄, R a b → R b a) (two : Two R)
    (root : End R u) (w : Walk R u x y) :
    R x y ∧ ∃ S : Set V, u ∈ S ∧ x ∈ S ∧ y ∈ S ∧ ∀ a ∈ S, a ≠ y →
      (a = u ∨ ¬End R a) ∧ ∀ b, R a b → b ∈ S := by
  induction w with
  | @start y e =>
    refine ⟨e, {u, y}, by simp, by simp, by simp, ?_⟩
    intro a ha ne
    have au : a = u := (Set.mem_insert_iff.mp ha).resolve_right ne
    subst a
    exact ⟨.inl rfl, fun b h => by rw [root h e]; simp⟩
  | @step x y z _ e ne ih =>
    obtain ⟨xy, S, hu, hx, hy, closed⟩ := ih
    refine ⟨e, insert z S, .inr hu, .inr hy, .inl rfl, ?_⟩
    intro a ha az
    have aS : a ∈ S := (Set.mem_insert_iff.mp ha).resolve_left az
    by_cases ay : a = y
    · subst a
      refine ⟨.inr (fun last => ne (last (symm xy) e)), fun b h => ?_⟩
      rcases two (symm xy) e h ne with rfl | rfl
      · exact .inr hx
      · exact .inl rfl
    · obtain ⟨k, l⟩ := closed a aS ay
      exact ⟨k, fun b h => .inr (l b h)⟩

private theorem endpoints (symm : ∀ ⦃a b⦄, R a b → R b a) (two : Two R)
    (root : End R u) (ex : End R x) (ey : End R y) (xu : x ≠ u) (yu : y ≠ u)
    (rx : ReflTransGen R u x) (ry : ReflTransGen R u y) : x = y := by
  obtain ⟨a, w⟩ := (toWalk rx).resolve_left xu
  obtain ⟨ax, S, hu, ha, _, closed⟩ := saturated symm two root w
  have inside {b} (r : ReflTransGen R u b) : b ∈ S := by
    induction r with
    | refl => exact hu
    | @tail b c _ h ih =>
      by_cases eq : b = x
      · subst b
        rwa [ex h (symm ax)]
      · exact (closed b ih eq).2 c h
  by_contra ne
  exact ((closed y (inside ry) (Ne.symm ne)).1.resolve_left yu) ey

def bichrome (E : V → V → Prop) (c : V → V → K) (α β : K) (a b : V) : Prop :=
  E a b ∧ (c a b = α ∨ c a b = β)

variable {E : V → V → Prop} {c : V → V → K} {α β : K}

private theorem degree_two (h : Proper E c) : Two (bichrome E c α β) := by
  intro a b d z hb hd hz ne
  have diff : c a b ≠ c a d := fun eq => ne (h.uniq hb.1 hd.1 eq)
  have pick : c a z = c a b ∨ c a z = c a d := by
    rcases hb.2 with i | i <;> rcases hd.2 with j | j <;> rcases hz.2 with k | k <;> grind
  exact pick.imp (h.uniq hz.1 hb.1) (h.uniq hz.1 hd.1)

private theorem end_of_missing (h : Proper E c)
    (miss : Missing E c x α ∨ Missing E c x β) : End (bichrome E c α β) x := by
  intro b d hb hd
  apply h.uniq hb.1 hd.1
  rcases miss with m | m
  · exact (hb.2.resolve_left (m hb.1)).trans (hd.2.resolve_left (m hd.1)).symm
  · exact (hb.2.resolve_right (m hb.1)).trans (hd.2.resolve_right (m hd.1)).symm

/-- Doing the interchange off the root component keeps every root color
fixed. Any previously missing color other than α either stays missing or
is replaced by a missing α. At least one of the two β-free endpoints now
lacks α, so a fan can terminate there or sooner. -/
theorem interchange [DecidableEq K] (symm : ∀ ⦃a b⦄, E a b → E b a) (h : Proper E c)
    (mu : Missing E c u α) (mx : Missing E c x β) (my : Missing E c y β)
    (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) :
    ∃ d : V → V → K, Proper E d ∧ (∀ z, d u z = c u z) ∧
      (Missing E d x α ∨ Missing E d y α) ∧
      ∀ a i, i ≠ α → Missing E c a i → Missing E d a i ∨ Missing E d a α := by
  let R := bichrome E c α β
  let S := ReflTransGen R u
  have rev : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b e
    exact ⟨symm e.1, by rw [h.symm]; exact e.2⟩
  let σ := Equiv.swap α β
  let d := fun a b => if S a ∨ S b then c a b else σ (c a b)
  have here (a b) (ha : S a) : d a b = c a b := by simp [d, ha]
  have away (a b) (ha : ¬S a) (e : E a b) : d a b = σ (c a b) := by
    by_cases hb : S b
    · have off : ¬(c a b = α ∨ c a b = β) := fun k => ha (hb.tail (rev ⟨e, k⟩))
      have neq := not_or.mp off
      simp only [d, ite_eq_left (Or.inr hb : S a ∨ S b), σ,
        Equiv.swap_apply_of_ne_of_ne neq.1 neq.2]
    · simp [d, ha, hb]
  have change (a) (ha : ¬S a) (i) (m : Missing E c a i) : Missing E d a (σ i) := by
    intro b e eq
    rw [away a b ha e] at eq
    exact m e (σ.injective eq)
  have beta (a) (ha : ¬S a) (m : Missing E c a β) : Missing E d a α := by
    simpa [σ] using change a ha β m
  refine ⟨d, ⟨?_, ?_⟩, fun z => here u z .refl, ?_, ?_⟩
  · intro a b
    simp only [d, or_comm, h.symm a b]
  · intro a b z e f eq
    by_cases ha : S a
    · rw [here a b ha, here a z ha] at eq
      exact h.uniq e f eq
    · rw [away a b ha e, away a z ha f] at eq
      exact h.uniq e f (σ.injective eq)
  · by_cases hx : S x
    · have hy : ¬S y := fun k => xy (endpoints rev (degree_two h) (end_of_missing h (.inl mu))
        (end_of_missing h (.inr mx)) (end_of_missing h (.inr my)) xu yu hx k)
      exact .inr (beta y hy my)
    · exact .inl (beta x hx mx)
  · intro a i ne m
    by_cases ha : S a
    · left
      intro b e
      rw [here a b ha]
      exact m e
    · by_cases eq : i = β
      · subst i
        exact .inr (beta a ha m)
      · left
        simpa [σ, Equiv.swap_apply_of_ne_of_ne ne eq] using change a ha i m

end TotalColoring.Vizing
