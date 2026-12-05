import HypergraphTransversal.Counting
import HypergraphTransversal.Examples
import HypergraphTransversal.Components
import HypergraphTransversal.ModelIso

namespace HypergraphTransversal

def Independent (H : Hypergraph n) (I : List (Fin n)) : Prop :=
  ∀ e ∈ H.edges, ¬ e ⊆ I

def vertexComplement (I : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x => x ∉ I)

theorem independent_complement_iff (H : Hypergraph n) (I : List (Fin n)) :
    Independent H I ↔ IsTransversal H (vertexComplement I) := by
  constructor
  · intro h e he
    apply Classical.byContradiction
    intro hn
    apply h e he
    intro x hx
    by_cases hxi : x ∈ I
    · exact hxi
    · exact False.elim (hn ⟨x, List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using hxi⟩,hx⟩)
  · intro h e he hs
    obtain ⟨x,hx,hxe⟩ := h e he
    have xi := hs hxe
    simp [vertexComplement,xi] at hx

theorem vertexComplement_partition (I : List (Fin n)) (hi : I.Nodup) :
    n = I.length + (vertexComplement I).length := by
  have ha := indicator_size (List.nodup_finRange n) hi (fun {_} _ => List.mem_finRange _)
  have hc := List.length_eq_countP_add_countP (fun x => decide (x ∈ I)) (l := List.finRange n)
  have hi' := mass_indicator (List.finRange n) (fun x => decide (x ∈ I))
  simp only [decide_eq_true_eq] at hi'
  rw [← hi', ha, List.length_finRange, List.countP_eq_length_filter] at hc
  simpa [vertexComplement] using hc

/-- Independence coefficients in the degree-at-most-four Eustis–Henning–Yeo theorem,
    with common denominator 13650. -/
def ehyIndependenceWeight (i : Nat) : Nat := [0,10920,10185,9450,8918][i]?.getD 0

def fiveBaseWeight (i : Nat) : Nat := [0,1365,1755,2100,2366][i]?.getD 0

def EHYIndependenceBound (H : Hypergraph n) : Prop :=
  ∃ I, I.Nodup ∧ Independent H I ∧ potential H ehyIndependenceWeight ≤ 13650*I.length

def EHYDomain (H : Hypergraph n) : Prop :=
  Uniform H 5 ∧ MaxDegree H 4 ∧ IsSimple H ∧ Connected H

/-- Any two connected simple counterexamples to the authors' degree-four inequality
    belong to the same isomorphism class. -/
def EHY2016 : Prop :=
  ∀ {m n} (M : Hypergraph m) (H : Hypergraph n), EHYDomain M → EHYDomain H →
    ¬ EHYIndependenceBound M → ¬ EHYIndependenceBound H → Nonempty (ModelIso M H)

private theorem active_degree_pos {H : Hypergraph n} {v} (h : Active H v) : 0 < degree H v := by
  obtain ⟨e,he,hv⟩ := h
  exact List.countP_pos_iff.mpr ⟨e,he,by simpa using hv⟩

private theorem published_pointwise (d : Nat) (lo : 0 < d) (hi : d ≤ 4) :
    13650 ≤ ehyIndependenceWeight d + 2 * fiveBaseWeight d := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem five_cover_of_independent {H : Hypergraph n} (hd : MaxDegree H 4)
    (act : ∀ v, Active H v) (pub : EHYIndependenceBound H) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ 6825*T.length ≤ potential H fiveBaseWeight := by
  obtain ⟨I,hi,hi',hb⟩ := pub
  refine ⟨vertexComplement I,(List.nodup_finRange _).filter _,(independent_complement_iff H I).mp hi',?_⟩
  have hs := mass_mono (List.finRange n) (f := fun _ => 13650)
    (g := fun v => ehyIndependenceWeight (degree H v) + 2 * fiveBaseWeight (degree H v))
    (fun v _ => published_pointwise _ (active_degree_pos (act v)) (hd v))
  rw [mass_const, List.length_finRange, mass_add, mass_mul] at hs
  change 13650*n ≤ potential H ehyIndependenceWeight + 2 * potential H fiveBaseWeight at hs
  have hh := vertexComplement_partition I hi
  omega

private theorem ehy_connected : Connected ehy := by
  have near : ∀ x : Fin 8, ∃ e ∈ ehy.edges, x ∈ e ∧ (0 ∈ e ∨ 3 ∈ e) := by decide
  refine ⟨⟨by decide,?_⟩,?_⟩
  · intro p hp
    have bridge : ∃ e ∈ ehy.edges, (0 : Fin 8) ∈ e ∧ (3 : Fin 8) ∈ e := by decide
    obtain ⟨g,hg,h0,h3⟩ := bridge
    have same : ∀ x : Fin 8, p x ↔ p 0 := by
      intro x
      obtain ⟨e,he,hx,he0|he3⟩ := near x
      · exact ⟨hp e he x hx 0 he0,hp e he 0 he0 x hx⟩
      · exact ⟨fun h => hp g hg 3 h3 0 h0 (hp e he x hx 3 he3 h),
          fun h => hp e he 3 he3 x hx (hp g hg 0 h0 3 h3 h)⟩
    by_cases h : p 0
    · exact Or.inl (fun x _ => (same x).mpr h)
    · exact Or.inr (fun x _ hx => h ((same x).mp hx))
  · intro x
    obtain ⟨e,he,hx,_⟩ := near x
    exact ⟨e,he,hx⟩

theorem ehy_domain : EHYDomain ehy := by
  exact ⟨by unfold Uniform; decide,by unfold MaxDegree; decide,by unfold IsSimple; decide,ehy_connected⟩

theorem ehy_fails_published : ¬ EHYIndependenceBound ehy := by
  rintro ⟨I,hi,hi',hb⟩
  have ht := ehy_tau.2 _ ((independent_complement_iff ehy I).mp hi')
  have hp := vertexComplement_partition I hi
  have calcWeight : potential ehy ehyIndependenceWeight = 82215 := by decide
  omega

/-- The published independence inequality with the forbidden type identified. -/
def EHY2016Named : Prop :=
  ∀ {n} (H : Hypergraph n), EHYDomain H → ¬ Nonempty (ModelIso ehy H) →
    EHYIndependenceBound H

theorem ehy_named_of_unique (pub : EHY2016) : EHY2016Named := by
  intro n H dom hne
  apply Classical.byContradiction
  intro bad
  exact hne (pub ehy H ehy_domain dom ehy_fails_published bad)

theorem five_on_connected (pub : EHY2016Named) (H : Hypergraph n) (dom : EHYDomain H) :
    ∃ T : List (Fin n), T.Nodup ∧ IsTransversal H T ∧ 6825*T.length ≤ potential H fiveBaseWeight := by
  by_cases h : Nonempty (ModelIso ehy H)
  · obtain ⟨iso⟩ := h
    apply iso.coverBound
    obtain ⟨T,ht,hc,hlen⟩ := ehy_tau.1
    exact ⟨T,ht,hc,by rw [hlen]; exact Nat.le_of_eq ehy_weight.symm⟩
  · exact five_cover_of_independent dom.2.1 dom.2.2.2.2 (pub H dom h)

theorem ehy_named_implies_deg4_base (pub : EHY2016Named) : Deg4BaseFive := by
  apply degreeBound_of_connected fiveBaseWeight (by decide)
  · have table : ∀ a b : Fin 5, a.val ≤ b.val → fiveBaseWeight a.val ≤ fiveBaseWeight b.val := by decide
    intro i j hij hj
    exact table ⟨i, by omega⟩ ⟨j, by omega⟩ hij
  · intro n H hu hd hs hc
    exact five_on_connected pub H ⟨hu,hd,hs,hc⟩

theorem ehy2016_implies_deg4_base (pub : EHY2016) : Deg4BaseFive :=
  ehy_named_implies_deg4_base (ehy_named_of_unique pub)

end HypergraphTransversal
