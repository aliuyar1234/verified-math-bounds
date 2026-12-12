module

public import TotalColoring.Kempe

/-!
# Rotating a fan

The uncolored edge is uv. From a possible last vertex x we can append a
spoke uz if its original color is missing at x. Reflexive transitive closure
describes all possible last vertices. We keep simultaneous witnesses for a
finite fan prefix, so revisiting a vertex simply reuses its earlier rotation.
The proof never needs a list of distinct vertices or a choice of longest fan.
-/

@[expose] public section
namespace TotalColoring.Vizing
open Relation Function
open scoped Classical

variable {V K : Type*}

def withEdge (E : V → V → Prop) (u v a b : V) : Prop :=
  E a b ∨ s(a, b) = s(u, v)

def spokes (E : V → V → Prop) (u v : V) : Set V := {z | E u z ∨ z = v}

def step (E : V → V → Prop) (c : V → V → K) (u x z : V) : Prop :=
  E u z ∧ Missing E c x (c u z)

def Fan (E : V → V → Prop) (c : V → V → K) (u v x : V) : Prop :=
  ReflTransGen (step E c u) v x

variable {E : V → V → Prop} {c : V → V → K} {u v x y z : V} {i : K}

theorem Fan.spoke (h : Fan E c u v x) : x ∈ spokes E u v := by
  rcases ReflTransGen.cases_tail h with eq | ⟨_, _, e⟩
  · exact .inr eq
  · exact .inl e.1

theorem Fan.extend (h : Fan E c u v x) (e : E u z) (m : Missing E c x (c u z)) :
    Fan E c u v z := ReflTransGen.tail h ⟨e, m⟩

/-- A legal assignment on a set of spokes. Colors away from u stay fixed. -/
private structure Star (E : V → V → Prop) (u : V) (c : V → V → K)
    (S : Set V) (f : V → K) : Prop where
  inj : Set.InjOn f S
  ok : ∀ ⦃a b⦄, a ∈ S → E a b → b ≠ u → c a b ≠ f a

private theorem Star.grow {S T : Set V} {f : V → K} (h : Star E u c S f)
    (sub : ∀ a ∈ T, a ≠ x → a ∈ S) (m : Missing E c x i)
    (free : ∀ a ∈ T, a ≠ x → f a ≠ i) :
    Star E u c T (update f x i) := by
  constructor
  · intro a ha b hb eq
    by_cases ax : a = x
    · subst a
      by_cases bx : b = x
      · exact bx.symm
      · rw [update_self, update_of_ne bx] at eq
        exact (free b hb bx eq.symm).elim
    by_cases bx : b = x
    · subst b
      rw [update_self, update_of_ne ax] at eq
      exact (free a ha ax eq).elim
    rw [update_of_ne ax, update_of_ne bx] at eq
    exact h.inj (sub a ha ax) (sub b hb bx) eq
  · intro a b ha e ne
    by_cases ax : a = x
    · subst a
      rw [update_self]
      exact m e
    · rw [update_of_ne ax]
      exact h.ok (sub a ha ax) e ne

private theorem Star.install {f : V → K} (h : Star E u c (spokes E u v) f)
    (p : Proper E c) (symm : ∀ ⦃a b⦄, E a b → E b a) :
    ∃ d, Proper (withEdge E u v) (d : V → V → K) := by
  have root {a} (e : withEdge E u v u a) : a ∈ spokes E u v := by
    rcases e with e | e
    · exact .inl e
    · rcases Sym2.eq_iff.mp e with k | ⟨uv, au⟩
      · exact .inr k.2
      · exact .inr (au.trans uv)
  have rev {a b} (e : withEdge E u v a b) : withEdge E u v b a :=
    e.imp (fun k => symm k) (fun k => Sym2.eq_swap.trans k)
  have off {a b} (e : withEdge E u v a b) (na : a ≠ u) (nb : b ≠ u) : E a b := by
    refine e.resolve_right (fun k => ?_)
    exact (Sym2.eq_iff.mp k).elim (fun h => na h.1) (fun h => nb h.2)
  refine ⟨fun a b => if a = u then f b else if b = u then f a else c a b, ?_, ?_⟩
  · intro a b
    by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb, p.symm a b]
  · intro a b z e k eq
    by_cases au : a = u
    · subst a
      exact h.inj (root e) (root k) (by simpa using eq)
    simp only [ite_eq_right au] at eq
    by_cases bu : b = u
    · subst b
      by_cases zu : z = u
      · exact zu.symm
      rw [ite_eq_left rfl, ite_eq_right zu] at eq
      exact (h.ok (root (rev e)) (off k au zu) zu eq.symm).elim
    by_cases zu : z = u
    · subst z
      rw [ite_eq_right bu, ite_eq_left rfl] at eq
      exact (h.ok (root (rev k)) (off e au bu) bu eq).elim
    rw [ite_eq_right bu, ite_eq_right zu] at eq
    exact p.uniq (off e au bu) (off k au zu) eq

private def others (E : V → V → Prop) (u v x : V) : Set V :=
  {z | z ∈ spokes E u v ∧ z ≠ x}

/-- A rotation exposes x, uses only original spoke colors, and changes no
spoke outside the fan prefix S. -/
private def Rotation (E : V → V → Prop) (c : V → V → K) (u v : V)
    (S : Set V) (x : V) : Prop :=
  ∃ f : V → K, Star E u c (others E u v x) f ∧
    (∀ a ∈ others E u v x, ∃ b, E u b ∧ f a = c u b) ∧ ∀ a ∉ S, f a = c u a

private theorem original (p : Proper E c) (symm : ∀ ⦃a b⦄, E a b → E b a) :
    Rotation E c u v {v} v := by
  have edge {a} (ha : a ∈ others E u v v) : E u a := ha.1.resolve_right ha.2
  refine ⟨c u, ⟨?_, ?_⟩, fun a ha => ⟨a, edge ha, rfl⟩, fun _ _ => rfl⟩
  · exact fun _ ha _ hb => p.uniq (edge ha) (edge hb)
  · intro a b ha e ne eq
    exact ne (p.uniq e (symm (edge ha)) (eq.trans (p.symm u a)))

private theorem rotated (p : Proper E c) (symm : ∀ ⦃a b⦄, E a b → E b a)
    (reach : Fan E c u v x) : ∃ S : Set V, x ∈ S ∧ ∀ a ∈ S, Rotation E c u v S a := by
  unfold Fan at reach
  induction reach with
  | refl =>
    refine ⟨{v}, rfl, fun a ha => ?_⟩
    have av : a = v := ha
    subst a
    exact original p symm
  | @tail a b _ e ih =>
    obtain ⟨S, ha, rot⟩ := ih
    by_cases hb : b ∈ S
    · exact ⟨S, hb, rot⟩
    refine ⟨insert b S, .inl rfl, ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with wb | ws
    · subst w
      obtain ⟨f, star, ran, fixed⟩ := rot a ha
      have sub (j) (hj : j ∈ others E u v b) (ja : j ≠ a) : j ∈ others E u v a :=
        ⟨hj.1, ja⟩
      have ba : b ≠ a := by rintro rfl; exact hb ha
      have bound : b ∈ others E u v a := ⟨.inl e.1, ba⟩
      have free (j) (hj : j ∈ others E u v b) (ja : j ≠ a) : f j ≠ c u b := by
        intro eq
        exact hj.2 (star.inj (sub j hj ja) bound (eq.trans (fixed b hb).symm))
      refine ⟨update f a (c u b), star.grow sub e.2 free, ?_, ?_⟩
      · intro j hj
        by_cases ja : j = a
        · subst j
          exact ⟨b, e.1, update_self _ _ _⟩
        · rw [update_of_ne ja]
          exact ran j (sub j hj ja)
      · intro j hj
        have out : j ∉ S := fun k => hj (.inr k)
        have ja : j ≠ a := by rintro rfl; exact out ha
        rw [update_of_ne ja, fixed j out]
    · obtain ⟨f, star, ran, fixed⟩ := rot w ws
      exact ⟨f, star, ran, fun j hj => fixed j (fun k => hj (.inr k))⟩

/-- Shift the fan to a reachable spoke and use a common missing color. -/
theorem fill (p : Proper E c) (symm : ∀ ⦃a b⦄, E a b → E b a)
    (reach : Fan E c u v x) (mu : Missing E c u i) (mx : Missing E c x i) :
    ∃ d, Proper (withEdge E u v) (d : V → V → K) := by
  obtain ⟨_, hx, rot⟩ := rotated p symm reach
  obtain ⟨f, star, ran, _⟩ := rot x hx
  have sub (j) (hj : j ∈ spokes E u v) (ne : j ≠ x) : j ∈ others E u v x := ⟨hj, ne⟩
  have free (j) (hj : j ∈ spokes E u v) (ne : j ≠ x) : f j ≠ i := by
    obtain ⟨b, e, eq⟩ := ran j (sub j hj ne)
    rw [eq]
    exact mu e
  exact (star.grow sub mx free).install p symm

end TotalColoring.Vizing
