import ShortestCycleCover.MarkedRank
import ShortestCycleCover.EarRank
import ShortestCycleCover.IsolatedPentagons

namespace ShortestCycleCover.Graph

noncomputable def touched (Q : Graph) (T : Q.Mask) (v : Q.Vertex) := decide (0<Q.degree T v)

theorem roots_rank {Q : Graph} (T : Q.Mask) (sel : Q.Vertex → Bool) :
    Q.rankByRoots (Q.rankRoot T sel)+(Q.representatives T).length=Q.n := by
  let root := Q.rankRoot T sel
  let rep := Q.representative T
  let fixed := Q.vertices.filter (fun v => decide (root v=v))
  have idem (v : Q.Vertex) : root (root v)=root v := Q.rankRoot_same _ _ _ _ (Q.rankRoot_class _ _ _)
  have same (u v : Q.Vertex) (h : rep u=rep v) : root u=root v := Q.rankRoot_same _ _ _ _ h
  have perm : (fixed.map rep).Perm (Q.representatives T) := by
    have nd : fixed.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    have mapND : (fixed.map rep).Nodup := by
      apply List.pairwise_map.mpr; apply List.Pairwise.imp_of_mem _ nd
      intro a b ha hb ne eq
      have u : root a=a := of_decide_eq_true (List.mem_filter.mp ha).2
      have v : root b=b := of_decide_eq_true (List.mem_filter.mp hb).2
      exact ne (u.symm.trans ((same a b eq).trans v))
    apply (List.perm_ext_iff_of_nodup mapND (List.filter_sublist.nodup (List.nodup_finRange _))).mpr
    intro v; constructor
    · intro h; obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Q.representative_idem _ _)⟩
    · intro hv
      have fix : rep v=v := of_decide_eq_true (List.mem_filter.mp hv).2
      exact List.mem_map.mpr ⟨root v,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (idem v)⟩,(Q.rankRoot_class T sel v).trans fix⟩
  have ranks := Q.rank_difference root
  have counts := perm.length_eq; rw [List.length_map] at counts
  change _+fixed.length=Q.n at ranks
  change Q.rankByRoots root+(Q.representatives T).length=Q.n
  omega

theorem marked_rank_and_touched {Q : Graph} (T : Q.Mask) (sel : Q.Vertex → Bool)
    (proper : ∀ e, T e=true → Q.tail e≠Q.head e)
    (owner : ∀ e, T e=true → sel (Q.tail e)=true ∨ sel (Q.head e)=true)
    (degree : ∀ v, sel v=true → Q.degree T v≤5) :
    let r := Q.n-(Q.representatives T).length
    Q.size T≤5*r ∧ (Q.vertices.filter (fun v => Q.touched T v && !sel v)).length≤r := by
  have rank := marked_rank Q T sel proper owner degree
  have eq := roots_rank T sel
  let other := fun v => !sel v
  let root := Q.rankRoot T other
  have eq' := roots_rank T other
  have selected (v : Q.Vertex) (touch : Q.touched T v=true) : sel (root v)=true := by
    obtain ⟨e,he,hv⟩ := incident_exists T v (of_decide_eq_true touch)
    have same := Q.representative_edge T e he
    rcases (show Q.tail e=v ∨ Q.head e=v by simpa [incident] using hv) with a|b <;>
      rcases owner e he with h|k
    · have off : other (Q.tail e)=false := by simp [other,h]
      have result := Q.rankRoot_prefers T other v (Q.tail e) (by rw [a]) off
      simpa [root,other] using result
    · have off : other (Q.head e)=false := by simp [other,k]
      have result := Q.rankRoot_prefers T other v (Q.head e) (a ▸ same) off
      simpa [root,other] using result
    · have off : other (Q.tail e)=false := by simp [other,h]
      have result := Q.rankRoot_prefers T other v (Q.tail e) (b ▸ same.symm) off
      simpa [root,other] using result
    · have off : other (Q.head e)=false := by simp [other,k]
      have result := Q.rankRoot_prefers T other v (Q.head e) (by rw [b]) off
      simpa [root,other] using result
  have cost : (Q.vertices.filter (fun v => Q.touched T v && !sel v)).length≤Q.rankByRoots root := by
    unfold rankByRoots; simp only [← nsum_bool]
    apply nsum_mono; intro v _
    cases hit : Q.touched T v <;> cases sv : sel v <;> simp
    have yes := selected v hit
    have ne : root v≠v := by intro eq; rw [eq,sv] at yes; contradiction
    simp [ne]
  change Q.rankByRoots root+_=Q.n at eq'
  exact ⟨by omega,by omega⟩

end ShortestCycleCover.Graph
