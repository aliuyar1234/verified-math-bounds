import CrossingLemma.Probability
namespace CrossingLemma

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

/-- A deletion owns its six selected crossing occurrences. The remaining
crossings, including any extra crossings at this deletion, are separate entries. -/
structure MarkedEdge (n : Nat) where
  center : Mask n
  partners : List (Mask n)
  six : partners.length = 6
  centerSize : size n center = 2
  partnerSize : ∀ e ∈ partners, size n e = 2

def MarkedEdge.event (g : MarkedEdge n) := unionFrom g.center g.partners
def MarkedEdge.points (g : MarkedEdge n) := g.partners.map (joinMask n g.center)

theorem marked_arity (g : MarkedEdge n) : size n g.event ≤ 14 := by
  have := union_size g.partners g.center g.partnerSize; rw [g.six,g.centerSize] at this; exact this

theorem marked_survival (g : MarkedEdge n) (s : Mask n) (h : survives n g.event s = true) :
    survives n g.center s = true ∧ observed g.points s = 6 := by
  rw [MarkedEdge.event,union_survives,Bool.and_eq_true] at h
  obtain ⟨hc,hs⟩ := h
  refine ⟨hc,?_⟩
  unfold observed
  rw [total_congr _ (g := fun _ => 1) (by
    intro w hw; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    simp [oneIf,survives_join,hc,List.all_eq_true.mp hs j hj]), total_const]
  simp [MarkedEdge.points,g.six]

/-- Crossing entries assigned to different deletions are disjoint occurrences
in this concatenation. -/
structure ReplayLayout (D : SimpleDrawingModel n) where
  marks : List (MarkedEdge n)
  otherEdges : List (Mask n)
  otherCrossings : List (Mask n)
  edgeOrder : D.edges.Perm (marks.map MarkedEdge.center ++ otherEdges)
  crossingOrder : D.crossings.Perm (marks.flatMap MarkedEdge.points ++ otherCrossings)

def eventCount {D : SimpleDrawingModel n} (R : ReplayLayout D) (s : Mask n) := observed (R.marks.map MarkedEdge.event) s

theorem observed_append (xs ys : List (Mask n)) (s : Mask n) :
    observed (xs++ys) s = observed xs s + observed ys s := by
  unfold observed total; rw [List.map_append,List.sum_append]

theorem observed_perm {xs ys : List (Mask n)} (h : xs.Perm ys) (s : Mask n) :
    observed xs s = observed ys s  := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun z => oneIf (survives n a s)+z) ih
  | swap a b l => change oneIf _ + (oneIf _ + observed l s) = oneIf _ + (oneIf _ + observed l s); grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem replay_counts {D : SimpleDrawingModel n} (R : ReplayLayout D) (s : Mask n) :
    eventCount R s ≤ observed D.edges s ∧ 6*eventCount R s ≤ observed D.crossings s := by
  have nonneg (w : List (Mask n)) : 0 ≤ observed w s :=
    total_nonneg w fun i _ => by unfold oneIf; split <;> decide +kernel
  have aux (l : List (MarkedEdge n)) :
      observed (l.map MarkedEdge.event) s ≤ observed (l.map MarkedEdge.center) s ∧
      6*observed (l.map MarkedEdge.event) s ≤ observed (l.flatMap MarkedEdge.points) s := by
    induction l with
    | nil => simp [observed, total]
    | cons g gs ih =>
      rw [List.map_cons,List.map_cons,List.flatMap_cons,observed_append]
      obtain ⟨he,hx⟩ := ih
      change oneIf (survives n g.event s)+observed (gs.map MarkedEdge.event) s ≤
        oneIf (survives n g.center s)+observed (gs.map MarkedEdge.center) s ∧
        6*(oneIf (survives n g.event s)+observed (gs.map MarkedEdge.event) s) ≤
          observed g.points s+observed (gs.flatMap MarkedEdge.points) s
      by_cases hg : survives n g.event s = true
      · obtain ⟨hc, hp⟩ := marked_survival g s hg
        rw [show oneIf (survives n g.event s) = 1 by simp [oneIf,hg],
            show oneIf (survives n g.center s) = 1 by simp [oneIf,hc], hp]; grind
      · have := nonneg g.points
        have hc : 0 ≤ oneIf (survives n g.center s) := by unfold oneIf; split <;> decide +kernel
        rw [show oneIf (survives n g.event s) = 0 by simp [oneIf,hg]]
        grind
  obtain ⟨he,hx⟩ := aux R.marks
  unfold eventCount
  rw [observed_perm R.edgeOrder,observed_perm R.crossingOrder,observed_append,observed_append]
  have := nonneg R.otherEdges; have := nonneg R.otherCrossings; grind

theorem replay_moments {D : SimpleDrawingModel n} (marks : List (Mask n))
    (arity : ∀ w ∈ marks, size n w ≤ 14) {a b c p : Q} (hp : 0 < p) (hp' : p ≤ 1) (ha : a ≤ 6)
    (cap : (D.edges.length : Q)-c*D.vertices.length ≤ marks.length)
    (residualX : Mask n → Q)
    (residualLine : ∀ s, a*(observed D.edges s-observed marks s)-b*observed D.vertices s ≤ residualX s)
    (surviving : ∀ s, residualX s ≤ observed D.crossings s-6*observed marks s) :
    (a/p^2+(6-a)*p^10)*D.edges.length -
      (b/p^3+c*(6-a)*p^10)*D.vertices.length ≤ D.crossings.length := by
  let L := fun s => a*observed D.edges s+(-b)*observed D.vertices s
  have point (s) : (1 : Q)*L s+(6-a)*observed marks s ≤ observed D.crossings s := by
    have := residualLine s; have := surviving s; dsimp [L]; grind
  have hh := expect_mono (Rat.le_of_lt hp) hp' n point
  rw [expect_linear, expected_uniform _ _ 4 D.crossingSize] at hh
  dsimp only [L] at hh
  rw [expect_linear,expected_uniform _ _ 2 D.edgeSize,expected_uniform _ _ 1 D.vertexSize] at hh
  have events := expected_bounded_below (Rat.le_of_lt hp) hp' marks 14 arity
  change _ ≤ expect p n (observed marks) at events
  have ec := Rat.mul_le_mul_of_nonneg_right cap (Rat.pow_nonneg (n := 14) (Rat.le_of_lt hp))
  have eb := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ec events) (show 0 ≤ 6-a by grind)
  apply Rat.le_of_mul_le_mul_right (c := p^4) _ (Rat.pow_pos hp)
  have nz (k : Nat) : p^k ≠ 0 := by have := Rat.pow_pos (n := k) hp; grind
  have := Rat.div_mul_cancel (a := a) (nz 2); have := Rat.div_mul_cancel (a := b) (nz 3)
  have eq : ((a/p^2+(6-a)*p^10)*D.edges.length -
      (b/p^3+c*(6-a)*p^10)*D.vertices.length)*p^4 =
      a*(D.edges.length*p^2)+(-b)*(D.vertices.length*p^1) +
        (6-a)*((D.edges.length-c*D.vertices.length)*p^14) := by grind
  rw [eq]; grind only

/-- Apply the incoming line to the replay residual. residualX counts crossings
in the drawing left by removing every successfully marked centre edge. -/
theorem six_marked_replay {D : SimpleDrawingModel n} (R : ReplayLayout D)
    {a b c p : Q} (hp : 0 < p) (hp' : p ≤ 1) (ha : a ≤ 6)
    (cap : (R.otherEdges.length : Q) ≤ c*D.vertices.length)
    (residualX : Mask n → Q)
    (residualLine : ∀ s, a*(observed D.edges s-eventCount R s)-b*observed D.vertices s ≤ residualX s)
    (surviving : ∀ s, residualX s ≤ observed D.crossings s-6*eventCount R s) :
    (a/p^2+(6-a)*p^10)*D.edges.length -
      (b/p^3+c*(6-a)*p^10)*D.vertices.length ≤ D.crossings.length := by
  have len := R.edgeOrder.length_eq
  simp only [List.length_append,List.length_map] at len
  have eql : (D.edges.length : Q) = R.marks.length+(R.otherEdges.length : Q) := by exact_mod_cast len
  apply replay_moments (R.marks.map MarkedEdge.event) _ hp hp' ha _ residualX residualLine surviving
  · intro w hw; obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw; exact marked_arity g
  · simp only [List.length_map]; grind

end CrossingLemma
