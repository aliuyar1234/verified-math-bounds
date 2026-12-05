import HypergraphTransversal.Defs

namespace HypergraphTransversal

/-- Edges are distinct as sets, independently of their vertex order. -/
def IsSimple (H : Hypergraph n) : Prop :=
  H.edges.Pairwise (fun e f => ¬ List.Perm e f)

private def representatives [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | e :: es =>
    if ∃ f ∈ es, List.Perm e f then representatives es else e :: representatives es

private theorem representatives_sublist [DecidableEq α] (es : List (List α)) :
    (representatives es).Sublist es := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    rw [representatives]
    split
    · exact ih.cons _
    · exact ih.cons_cons _

private theorem representatives_simple [DecidableEq α] (es : List (List α)) :
    (representatives es).Pairwise (fun e f => ¬ List.Perm e f) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [representatives]
    split
    · exact ih
    · rename_i h
      exact .cons (fun f hf hp => h ⟨f,(representatives_sublist es).subset hf,hp⟩) ih

private theorem representative_exists [DecidableEq α] {e : List α} {es : List (List α)}
    (he : e ∈ es) : ∃ f ∈ representatives es, List.Perm e f := by
  induction es generalizing e with
  | nil => simp at he
  | cons g es ih =>
    rw [representatives]
    split
    · rename_i dup
      rcases List.mem_cons.mp he with rfl | he'
      · obtain ⟨f,hf,hgf⟩ := dup
        obtain ⟨r,hr,hfr⟩ := ih hf
        exact ⟨r,hr,hgf.trans hfr⟩
      · exact ih he'
    · rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨_,List.mem_cons_self,.refl _⟩
      · obtain ⟨r,hr,hpr⟩ := ih he'
        exact ⟨r,List.mem_cons_of_mem _ hr,hpr⟩

def simplePart (H : Hypergraph n) : Hypergraph n :=
  ⟨representatives H.edges, fun e he => H.nodup e ((representatives_sublist _).subset he)⟩

theorem simplePart_simple (H : Hypergraph n) : IsSimple (simplePart H) :=
  representatives_simple _

theorem simplePart_degree_le (H : Hypergraph n) (v : Fin n) :
    degree (simplePart H) v ≤ degree H v :=
  (representatives_sublist H.edges).countP_le

theorem simplePart_uniform {H : Hypergraph n} (h : Uniform H k) : Uniform (simplePart H) k :=
  fun e he => h e ((representatives_sublist _).subset he)

theorem simplePart_cover {H : Hypergraph n} {T : List (Fin n)}
    (ht : IsTransversal (simplePart H) T) : IsTransversal H T := by
  intro e he
  obtain ⟨f,hf,hp⟩ := representative_exists he
  obtain ⟨v,hv,hvf⟩ := ht f hf
  exact ⟨v,hv,hp.mem_iff.mpr hvf⟩

theorem simplePart_cover_iff (H : Hypergraph n) (T : List (Fin n)) :
    IsTransversal (simplePart H) T ↔ IsTransversal H T :=
  ⟨simplePart_cover, fun ht e he => ht e ((representatives_sublist _).subset he)⟩

theorem simplePart_potential_le (H : Hypergraph n) (w : Nat → Nat) (hd : MaxDegree H D)
    (mono : ∀ a b, a ≤ b → b ≤ D → w a ≤ w b) :
    potential (simplePart H) w ≤ potential H w := by
  unfold potential
  induction List.finRange n with
  | nil => simp
  | cons v vs ih =>
    exact Nat.add_le_add (mono _ _ (simplePart_degree_le H v) (hd v)) ih

end HypergraphTransversal
