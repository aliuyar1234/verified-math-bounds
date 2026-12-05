import ShortestCycleCover.Matching

namespace ShortestCycleCover

theorem total_strict {xs : List α} {f g : α → Rat}
    (le : ∀ a ∈ xs, f a ≤ g a) (lt : ∃ a ∈ xs, f a < g a) :
    total xs f < total xs g := by
  induction xs with
  | nil => simp at lt
  | cons a xs ih =>
    have h := le a (by simp)
    have ht (x : _) (hx : x ∈ xs) := le x (by simp [hx])
    obtain ⟨b,hb,hb'⟩ := lt
    rcases List.mem_cons.mp hb with rfl | hb
    · have := total_mono ht; simp only [total_cons]; grind
    · have := ih ht ⟨_,hb,hb'⟩; simp only [total_cons]; grind

theorem Distribution.on_face (d : Distribution α) (f : α → Rat) (c : Rat)
    (lo : ∀ x ∈ d.outcomes, c ≤ f x) (eq : d.mean f = c)
    {x : α} (member : x ∈ d.outcomes) (pos : 0<d.weight x) : f x=c := by
  have h := lo x member
  by_cases same : c=f x
  · exact same.symm
  · have hl := Rat.lt_of_le_of_ne h same
    have contra : d.mean (fun _ => c) < d.mean f := by
      apply total_strict
      · intro a ha; exact Rat.mul_le_mul_of_nonneg_left (lo a ha) (d.nonnegative a ha)
      · exact ⟨x,member,Rat.mul_lt_mul_of_pos_left hl pos⟩
    rw [d.const, eq] at contra; grind

theorem Distribution.nonempty (d : Distribution α) : ∃ x, x ∈ d.outcomes := by
  have hn := d.normalized
  cases h : d.outcomes with
  | nil => rw [h, total_nil] at hn; grind
  | cons a xs => exact ⟨a,by simp⟩

namespace Graph

def complement {G : Graph} (M : G.Mask) : G.Mask := fun e => !M e

theorem complement_degree {G : Graph} (M : G.Mask) (v : G.Vertex) :
    G.degree (complement M) v + G.degree M v = G.degree (fun _ => true) v := by
  unfold degree
  change nsum G.edges _ + nsum G.edges _ = nsum G.edges _
  rw [← nsum_add]; apply nsum_congr; intro e _
  cases h : M e <;> simp [complement, h]

theorem crossing_mean {G : Graph} (D : Distribution G.Mask) (y : G.Edge → Rat)
    (marginal : ∀ e, D.mean (fun M => indicator (M e)) = y e) (S : G.Vertex → Bool) :
    D.mean (fun M => (G.crossing M S : Rat)) =
    total G.edges (fun e => indicator (G.cut S e) * y e) := by
  have product (a b : Bool) : indicator (a && b) = indicator b * indicator a := by
    cases a <;> cases b <;> simp [indicator]
  simp only [crossing, rat_size, product, Distribution.sum, Distribution.scale, marginal]

theorem tight_cut_factors {G : Graph} (c : G.Cubic) (br : G.Bridgeless)
    (D : Distribution G.Mask) (y : G.Edge → Rat)
    (supported : ∀ M ∈ D.outcomes, G.Matching M ∧ 0 < D.weight M)
    (marginal : ∀ e, D.mean (fun M => indicator (M e)) = y e)
    (tight : ∀ S, G.size (G.cut S)=3 → total G.edges (fun e => indicator (G.cut S e)*y e)=1)
    (M : G.Mask) (hm : M ∈ D.outcomes) : G.OddFiveAfter (complement M) := by
  intro S external
  refine ⟨br S, ?_⟩
  intro cut3
  have hc := cubic_cut c S
  have odd : (G.vertices.filter S).length%2=1 := by omega
  have lo (N : G.Mask) (hn : N ∈ D.outcomes) : (1:Rat) ≤ (G.crossing N S : Rat) := by
    have h := regular_cut (supported N hn).1 S
    exact_mod_cast (show 1 ≤ G.crossing N S by omega)
  have he := (crossing_mean D y marginal S).trans (tight S cut3)
  have one := D.on_face _ 1 lo he hm (supported M hm).2
  have ident : G.crossing M S = G.size (G.cut S) := by
    unfold crossing size
    apply congrArg List.length
    apply List.filter_congr
    intro e _
    have hh := external e
    cases h : M e <;> simp_all [complement]
  rw [ident,cut3] at one; grind

theorem uniform_factors (ed : Edmonds) (G : Graph) (c : G.Cubic) (br : G.Bridgeless) :
    ∃ D : Distribution G.Mask,
      (∀ M ∈ D.outcomes, G.Matching M ∧ G.OddFiveAfter (complement M)) ∧
      ∀ e, D.mean (fun M => indicator (M e))=1/3 := by
  obtain ⟨D,hm,hy⟩ := uniform_matchings ed G c br
  refine ⟨D,fun M h => ⟨(hm M h).1, tight_cut_factors c br D _ hm hy ?_ M h⟩,hy⟩
  intro S hs
  have he (e : G.Edge) : indicator (G.cut S e)*(1/3)=(1/3)*indicator (G.cut S e) := by grind
  simp only [he, total_scale, ← rat_size, hs]; grind

/-- Sufficient path certificate that an edge lies in a thread of length at least q.
    The internal vertices are distinct and have degree two in the ambient graph. -/
def LongThreads (G : Graph) (C : G.Mask) (q : Nat) := ∀ e, C e=true →
  ∃ (t : Nat) (path : Fin t → G.Edge) (vs : Fin (t+1) → G.Vertex),
    q ≤ t ∧ (∃ i, path i=e) ∧ (∀ i j, path i=path j → i=j) ∧
    (∀ i, C (path i)=true ∧
      ((G.tail (path i)=vs i.castSucc ∧ G.head (path i)=vs i.succ) ∨
       (G.head (path i)=vs i.castSucc ∧ G.tail (path i)=vs i.succ))) ∧
    (∀ i, 0<i.val → i.val<t → G.degree (fun _ => true) (vs i)=2) ∧
    ∀ i j, vs i=vs j → i=j ∨ (i.val=0 ∧ j.val=t) ∨ (j.val=0 ∧ i.val=t)

/-- Alternative from the switching argument in the proof of Lemma 2.1.
    A missing label may be translated to the zero label on the circuit. -/
structure SongZhuThreads extends SongZhuUnit where
  alternative : ∀ (G : Graph) (C : G.Mask) (f : G.Flow) (q : Nat),
    G.Circuit C → G.LongThreads C q →
    (∃ t : G.Flow, sameOutside C f t ∧ zeros C t=0) ∨
    (∃ a b : G.Flow, sameOutside C f a ∧ sameOutside C f b ∧ zeros C a+q ≤ zeros C b)

def Pentagon (G : Graph) (P : G.Mask) := G.Circuit P ∧ G.size P=5

def IsolatedPentagon (G : Graph) (P : G.Mask) :=
  G.Pentagon P ∧ ∀ P', G.Pentagon P' → P≠P' → ∀ e, P e=true → P' e=false

def IsFactorPentagon (G : Graph) (F P : G.Mask) :=
  G.IsolatedPentagon P ∧ ∀ e, P e=true → F e=true

/-- The published Lemma 19 consequence of the good-flow and two-cover lemmas.
    The list counts each globally isolated pentagon of the factor once. -/
structure Lukotka19 where
  cover : ∀ (G : Graph) (F : G.Mask), G.Cubic → G.Bridgeless →
    (∀ v, G.degree F v=2) → G.OddFiveAfter F →
    ∀ ps : List G.Mask, ps.Nodup → (∀ P, P ∈ ps ↔ G.IsFactorPentagon F P) →
    ∃ C : G.Cover, 9*C.length ≤ 14*G.m+6*ps.length

/-- A graph-level corollary with only the published theorems as external inputs. -/
theorem no_isolated_pentagons (ed : Edmonds) (lk : Lukotka19) (G : Graph)
    (c : G.Cubic) (br : G.Bridgeless) (none : ∀ P, ¬ G.IsolatedPentagon P) :
    ∃ C : G.Cover, 9*C.length ≤ 14*G.m := by
  obtain ⟨D, factors, _⟩ := uniform_factors ed G c br
  obtain ⟨M, hm⟩ := D.nonempty
  obtain ⟨matchM, odd⟩ := factors M hm
  have deg (v : G.Vertex) : G.degree (complement M) v=2 := by
    have := complement_degree M v; have := c v; have := matchM v; omega
  have complete (P : G.Mask) : P ∈ ([] : List G.Mask) ↔ G.IsFactorPentagon (complement M) P := by
    simp only [List.not_mem_nil, false_iff]
    exact fun h => none P h.1
  simpa using lk.cover G _ c br deg odd [] (by simp) complete

end Graph
end ShortestCycleCover
