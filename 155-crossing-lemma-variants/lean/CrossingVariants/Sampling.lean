import CrossingVariants.Probability
namespace CrossingVariants

/-- Finite incidence lists. A crossing in a simple drawing has four different
endpoints, an edge has two, and a vertex has one. Each list entry is an object. -/
structure SimpleDrawingModel (n : Nat) where
  vertices : List (Mask n)
  edges : List (Mask n)
  crossings : List (Mask n)
  vertexSize : ∀ w ∈ vertices, size n w = 1
  edgeSize : ∀ w ∈ edges, size n w = 2
  crossingSize : ∀ w ∈ crossings, size n w = 4

def SampleLine (D : SimpleDrawingModel n) (a b : Q) : Prop :=
  ∀ s, a*observed D.edges s-b*observed D.vertices s ≤ observed D.crossings s

theorem standard_vertex_sampling {D : SimpleDrawingModel n} {a b p : Q}
    (line : SampleLine D a b) (hp : 0 < p) (hp' : p ≤ 1) :
    a/p^2*D.edges.length-b/p^3*D.vertices.length ≤ D.crossings.length := by
  have hh := expect_mono (Rat.le_of_lt hp) hp' n line
  have eq := expect_linear p a (-b) n (observed D.edges) (observed D.vertices)
  have he : expect p n (fun s => a*observed D.edges s-b*observed D.vertices s) =
      a*expect p n (observed D.edges)-b*expect p n (observed D.vertices) := by
    simpa only [Rat.sub_eq_add_neg, Rat.neg_mul] using eq
  rw [he,expected_uniform _ _ 2 D.edgeSize,expected_uniform _ _ 1 D.vertexSize,
    expected_uniform _ _ 4 D.crossingSize] at hh
  apply Rat.le_of_mul_le_mul_right (c := p^4) _ (Rat.pow_pos hp)
  have h₂ := Rat.div_mul_cancel (a := a) (show p^2 ≠ 0 by have := Rat.pow_pos (n := 2) hp; grind)
  have h₃ := Rat.div_mul_cancel (a := b) (show p^3 ≠ 0 by have := Rat.pow_pos (n := 3) hp; grind)
  have e : (a/p^2*D.edges.length-b/p^3*D.vertices.length)*p^4 =
      a*(D.edges.length*p^2)-b*(D.vertices.length*p^1) := by grind
  rw [e]; exact hh

def disjoint : (n : Nat) → Mask n → Mask n → Prop
  | 0, _, _ => True
  | n+1, (a,x), (b,y) => (a && b) = false ∧ disjoint n x y

def joinMask : (n : Nat) → Mask n → Mask n → Mask n
  | 0, _, _ => ()
  | n+1, (a,as'), (b,bs) => (a || b,joinMask n as' bs)

theorem join_size (n) (x y : Mask n) : size n (joinMask n x y) ≤ size n x+size n y := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; have h := ih x y
    cases a <;> cases b <;> simp [size,joinMask] <;> omega

theorem survives_join (n) (x y s : Mask n) :
    survives n (joinMask n x y) s = (survives n x s && survives n y s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; obtain ⟨c,s⟩ := s
    cases a <;> cases b <;> cases c <;> simp [survives,joinMask,ih]

def unionFrom (c : Mask n) (xs : List (Mask n)) := xs.foldl (joinMask n) c

theorem union_size (xs : List (Mask n)) (c : Mask n) (h : ∀ x ∈ xs, size n x = 2) :
    size n (unionFrom c xs) ≤ size n c+2*xs.length := by
  induction xs generalizing c with
  | nil => simp [unionFrom]
  | cons x xs ih =>
    have H := ih (joinMask n c x) (by grind)
    have J := join_size n c x; have := h x (by simp)
    change size n (unionFrom (joinMask n c x) xs) ≤ _
    simp only [List.length_cons]; omega

theorem union_survives (xs : List (Mask n)) (c s : Mask n) :
    survives n (unionFrom c xs) s = (survives n c s && xs.all (fun e => survives n e s)) := by
  induction xs generalizing c with
  | nil => simp [unionFrom]
  | cons x xs ih =>
    change survives n (unionFrom (joinMask n c x) xs) s = _
    rw [ih,survives_join,List.all_cons]; grind

theorem replay_moments {D : SimpleDrawingModel n} {r : Nat} (hr : 1 ≤ r) (marks : List (Mask n))
    (arity : ∀ w ∈ marks, size n w ≤ (2+2*r)) {a b c p : Q} (hp : 0 < p) (hp' : p ≤ 1) (ha : a ≤ r)
    (cap : (D.edges.length : Q)-c*D.vertices.length ≤ marks.length)
    (residualX : Mask n → Q)
    (residualLine : ∀ s, a*(observed D.edges s-observed marks s)-b*observed D.vertices s ≤ residualX s)
    (surviving : ∀ s, residualX s ≤ observed D.crossings s-(r : Q)*observed marks s) :
    (a/p^2+((r : Q)-a)*p^(2*r-2))*D.edges.length -
      (b/p^3+c*((r : Q)-a)*p^(2*r-2))*D.vertices.length ≤ D.crossings.length := by
  let L := fun s => a*observed D.edges s+(-b)*observed D.vertices s
  have point (s) : (1 : Q)*L s+((r : Q)-a)*observed marks s ≤ observed D.crossings s := by
    have := residualLine s; have := surviving s; dsimp [L]; grind
  have hh := expect_mono (Rat.le_of_lt hp) hp' n point
  rw [expect_linear, expected_uniform _ _ 4 D.crossingSize] at hh
  dsimp only [L] at hh
  rw [expect_linear,expected_uniform _ _ 2 D.edgeSize,expected_uniform _ _ 1 D.vertexSize] at hh
  have events := expected_bounded_below (Rat.le_of_lt hp) hp' marks (2+2*r) arity
  change _ ≤ expect p n (observed marks) at events
  have ec := Rat.mul_le_mul_of_nonneg_right cap (Rat.pow_nonneg (n := (2+2*r)) (Rat.le_of_lt hp))
  have eb := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ec events) (show 0 ≤ (r : Q)-a by grind)
  apply Rat.le_of_mul_le_mul_right (c := p^4) _ (Rat.pow_pos hp)
  have nz (k : Nat) : p^k ≠ 0 := by have := Rat.pow_pos (n := k) hp; grind
  have := Rat.div_mul_cancel (a := a) (nz 2); have := Rat.div_mul_cancel (a := b) (nz 3)
  have eq : ((a/p^2+((r : Q)-a)*p^(2*r-2))*D.edges.length -
      (b/p^3+c*((r : Q)-a)*p^(2*r-2))*D.vertices.length)*p^4 =
      a*(D.edges.length*p^2)+(-b)*(D.vertices.length*p^1) +
        ((r : Q)-a)*((D.edges.length-c*D.vertices.length)*p^(2+2*r)) := by
    have he : p^(2+2*r) = p^(2*r-2)*p^4 := by
      rw [show 2+2*r = (2*r-2)+4 by omega]; simp only [Nat.add_succ,Rat.pow_succ,Nat.add_zero]; grind
    rw [he]; grind
  rw [eq]; grind only

end CrossingVariants
