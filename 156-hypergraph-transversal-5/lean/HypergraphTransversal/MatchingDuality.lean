import HypergraphTransversal.TwoIncidence
import HypergraphTransversal.TwoPotential
import HypergraphTransversal.MatchingCover
import HypergraphTransversal.MatchingDefs

namespace HypergraphTransversal.Two

/-- Each pair of edge indices has a common representative. -/
def SharedPairs (H : Hypergraph n) (M : List (Fin H.edges.length × Fin H.edges.length)) : Prop :=
  ∀ p ∈ M, ∃ v, v ∈ H.edges[p.1] ∧ v ∈ H.edges[p.2]

private theorem pair_live (H : Hypergraph n) (T : List (Fin n)) (I : List (Fin H.edges.length))
    (hI : I.Nodup) (degreeBound : ∀ v : Fin n,
      (I.filter fun i => v ∈ H.edges[i]).length ≤ 2)
    (covered : ∀ i ∈ I, ∃ v ∈ T, v ∈ H.edges[i]) :
    ∃ M, Matching.ends M ⊆ I ∧ (Matching.ends M).Nodup ∧ SharedPairs H M ∧
      I.length ≤ T.length + M.length := by
  induction T generalizing I with
  | nil =>
    have h : I = [] := by
      cases I with
      | nil => rfl
      | cons i I => simpa using covered i (by simp)
    exact ⟨[], by simp [Matching.ends], by simp [Matching.ends],
      by simp [SharedPairs], by simp [h]⟩
  | cons v T ih =>
    let hit := I.filter fun i => v ∈ H.edges[i]
    let rest := I.filter fun i => !(decide (v ∈ H.edges[i]))
    have hpart : I.length = hit.length + rest.length := by
      simpa [hit, rest, List.countP_eq_length_filter] using
        (List.length_eq_countP_add_countP (fun i => decide (v ∈ H.edges[i])) (l := I))
    have hr : ∀ u : Fin n, (rest.filter fun i => u ∈ H.edges[i]).length ≤ 2 := by
      intro u
      apply Nat.le_trans _ (degreeBound u)
      exact (List.filter_sublist.filter _).length_le
    obtain ⟨M, hM, hN, hW, hL⟩ := ih rest (hI.filter _) hr (by
      intro i hi
      obtain ⟨hiI, hnot⟩ := List.mem_filter.mp hi
      obtain ⟨u, huT, hue⟩ := covered i hiI
      rcases List.mem_cons.mp huT with huv | hu
      · subst u
        have hnv : v ∉ H.edges[i] := by simpa using hnot
        exact False.elim (hnv hue)
      · exact ⟨u, hu, hue⟩)
    have hside : Matching.ends M ⊆ I := fun _ h => (List.mem_filter.mp (hM h)).1
    have hsize : hit.length ≤ 2 := degreeBound v
    by_cases small : hit.length ≤ 1
    · exact ⟨M, hside, hN, hW, by simp only [List.length_cons]; omega⟩
    · obtain ⟨a,b,hab⟩ : ∃ a b, hit = [a,b] := by
        cases hh : hit with
        | nil => simp [hh] at small
        | cons a xs =>
          cases xs with
          | nil => simp [hh] at small
          | cons b ys =>
            have hy : ys.length = 0 := by simp only [hh,List.length_cons] at hsize; omega
            exact ⟨a,b,by simp [List.length_eq_zero_iff.mp hy]⟩
      have ha : a ∈ hit := by simp [hab]
      have hb : b ∈ hit := by simp [hab]
      have ma := List.mem_filter.mp ha
      have mb := List.mem_filter.mp hb
      have hn : hit.Nodup := hI.filter _
      have hne : a ≠ b := by simpa [hab] using hn
      have outside : ∀ x ∈ hit, x ∉ Matching.ends M := by
        intro x hx hxe
        have hx1 := (List.mem_filter.mp hx).2
        have hx2 := (List.mem_filter.mp (hM hxe)).2
        have yes : v ∈ H.edges[x] := by simpa using hx1
        have no : v ∉ H.edges[x] := by simpa using hx2
        exact no yes
      refine ⟨(a,b) :: M, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change x ∈ a :: b :: Matching.ends M at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ma.1
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mb.1
        exact hside hx
      · change (a :: b :: Matching.ends M).Nodup
        simp [List.nodup_cons, hN, hne, outside a ha, outside b hb]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨v, by simpa using ma.2, by simpa using mb.2⟩
        · exact hW p hp
      · simp only [List.length_cons]
        omega

/-- Every cover in maximum degree two pays for all but the edges saved by disjoint pairs. -/
theorem matching_of_cover (H : Hypergraph n) (hd : MaxDegree H 2) (T : List (Fin n))
    (ht : IsTransversal H T) :
    ∃ M, (Matching.ends M).Nodup ∧ SharedPairs H M ∧
      H.edges.length ≤ T.length + M.length := by
  let I := List.finRange H.edges.length
  obtain ⟨M, _, hN, hW, hL⟩ := pair_live H T I (List.nodup_finRange _)
    (fun v => (inc_length H v).symm ▸ hd v) (by
    intro i _
    exact ht _ (List.getElem_mem _))
  exact ⟨M,hN,hW,by simpa [I] using hL⟩

/-- Reorient freely chosen endpoint pairs to match the incidence-list convention. -/
private theorem orient {H : Hypergraph n} (hd : MaxDegree H 2)
    (M : List (Fin H.edges.length × Fin H.edges.length))
    (hN : (Matching.ends M).Nodup) (hW : SharedPairs H M) :
    ∃ Q, Q ⊆ shared H ∧ (Matching.ends M).Perm (Matching.ends Q) ∧ Q.length = M.length := by
  induction M with
  | nil => exact ⟨[],by simp,.refl _,rfl⟩
  | cons p M ih =>
    obtain ⟨a,b⟩ := p
    change (a :: b :: Matching.ends M).Nodup at hN
    have hab : a ≠ b := fun he => (List.nodup_cons.mp hN).1 (by simp [he])
    obtain ⟨v,hv1,hv2⟩ := hW (a,b) (by simp)
    obtain ⟨Q,hsub,hperm,hlen⟩ := ih hN.tail.tail (fun q hq => hW q (by simp [hq]))
    rcases shared_of_inc_pair hd hab hv1 hv2 with h | h
    · exact ⟨(a,b) :: Q,List.cons_subset.mpr ⟨h,hsub⟩,
        (hperm.cons b).cons a,by simp [hlen]⟩
    · refine ⟨(b,a) :: Q,List.cons_subset.mpr ⟨h,hsub⟩,?_,by simp [hlen]⟩
      exact ((hperm.cons b).cons a).trans (List.Perm.swap _ _ _)

/-- The minimum cover size plus the maximum matching size is the number of indexed edges. -/
theorem degree_two_matching_identity {H : Hypergraph n} (hu : Uniform H 5)
    (hd : MaxDegree H 2) :
    ∃ t M, HasTau H t ∧ Matching.IsMaximum (shared H) M ∧ t + M.length = H.edges.length := by
  obtain ⟨t, hτ⟩ := exists_tau hu
  obtain ⟨⟨T,hT,hc,hcard⟩, hmin⟩ := hτ
  obtain ⟨P,hP,hW,hL⟩ := matching_of_cover H hd T hc
  obtain ⟨M, hME, hperm, hlen⟩ := orient hd P hP hW
  have elig : Matching.MatchingIn (shared H) M := ⟨hME,hperm.nodup hP⟩
  have bound (Q) (hQ : Matching.MatchingIn (shared H) Q) : t + Q.length ≤ H.edges.length := by
    obtain ⟨U,_,hU,hB⟩ := matching_cover hu Q hQ.2 (fun p hp => shared_witness H p (hQ.1 hp))
    have := hmin U hU
    omega
  have upper := bound M elig
  refine ⟨t,M,?_,⟨elig,?_⟩,by omega⟩
  · exact ⟨⟨T,hT,hc,hcard⟩,hmin⟩
  · intro Q hQ
    have := bound Q hQ
    omega

end HypergraphTransversal.Two
