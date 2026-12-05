import ShortestCycleCover.ProjectedCovers

namespace ShortestCycleCover.Graph

theorem zeros_eq_zero {G : Graph} {C : G.Mask} {q : G.Flow} (zero : zeros C q=0) {e : G.Edge}
    (inside : C e=true) : q.support e=true := by
  unfold zeros size at zero
  have empty := List.eq_nil_of_length_eq_zero zero
  have h := List.filter_eq_nil_iff.mp empty e (List.mem_finRange _)
  cases hz : q.support e <;> simp_all

structure ZeroBudget (G : Graph) where
  mask : G.Mask
  ceiling : Nat
  marked : Bool

def ZeroBudget.realZeros {G : Graph} (p : ZeroBudget G) (D : G.Mask) (q : G.Flow) :=
  zeros (surviving p.mask D) q

/-- Each marked factor component has an eligible internal contraction and
    a unit in the original zero ceiling, even if its initial flow was zero-free. -/
def Repairable (G : Graph) (D : G.Mask) (p : ZeroBudget G) :=
  let sub := fun e => p.mask e && D e
  1 ≤ p.ceiling ∧ (G.collapse sub).Circuit (surviving p.mask sub) ∧ G.size (surviving p.mask sub) ≤ 4

theorem zero_repair_account (sz : SongZhuUnit) (G : Graph) (D : G.Mask) (ps : List (ZeroBudget G))
    (disjoint : ps.Pairwise (fun a b => ∀ e, a.mask e=true → b.mask e=false))
    (good : ∀ p ∈ ps, p.marked=true → G.Repairable D p) (q : G.Flow)
    (bounds : ∀ p ∈ ps, zeros p.mask q ≤ p.ceiling) :
    ∃ t : G.Flow, (∀ e, (∀ p ∈ ps, p.mask e=false) → t.support e=q.support e) ∧
      ∀ p ∈ ps, p.realZeros D t+p.marked.toNat ≤ p.ceiling := by
  induction ps generalizing q with
  | nil => exact ⟨q,fun _ _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp disjoint
    have repair : ∃ b : G.Flow, sameOutside p.mask q b ∧ p.realZeros D b+p.marked.toNat ≤ p.ceiling := by
      cases hm : p.marked with
      | false =>
        have le : p.realZeros D q ≤ zeros p.mask q := by
          unfold ZeroBudget.realZeros zeros size; simp only [← nsum_bool]
          apply nsum_mono; intro e _
          unfold surviving; cases p.mask e <;> cases D e <;> cases q.support e <;> decide
        exact ⟨q,fun _ _ => rfl,by have := bounds p (by simp); simp; omega⟩
      | true =>
        obtain ⟨cap,circ,short⟩ := good p (by simp) hm
        let sub := fun e => p.mask e && D e
        obtain ⟨t,ext,z⟩ := repair_marked_pentagon sz G p.mask sub q (fun e h => ((Bool.and_eq_true _ _).mp h).1) circ short
        have eq : surviving p.mask D=surviving p.mask sub := by
          funext e; unfold surviving sub; cases p.mask e <;> cases D e <;> rfl
        exact ⟨t,ext,by unfold ZeroBudget.realZeros; rw [eq,z]; exact cap⟩
    obtain ⟨b,be,bc⟩ := repair
    have prior (r : ZeroBudget G) (hr : r ∈ ps) : zeros r.mask b ≤ r.ceiling := by
      have eq : zeros r.mask q=zeros r.mask b := zeros_local (by
        intro e he; exact be e (by have := apart r hr e; cases h : p.mask e <;> simp_all))
      rw [← eq]; exact bounds _ (by simp [hr])
    obtain ⟨t,te,ts⟩ := ih tail (fun r hr => good r (by simp [hr])) b prior
    refine ⟨t,?_,?_⟩
    · intro e unused; exact (te e (fun x hx => unused x (by simp [hx]))).trans (be e (unused p (by simp))).symm
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · have eq : r.realZeros D t=r.realZeros D b := zeros_local (by
          intro e he
          have hit := ((Bool.and_eq_true _ _).mp he).1
          exact te e (fun x hx => apart x hx e hit))
        rwa [eq]
      · exact ts r hr

theorem projectedA_count {G : Graph} (D F : G.Mask) (ef : G.Even F) (t : G.Flow)
    (full : ∀ e, F e=false → t.support e=true) :
    let A := coverA F ef t full
    (A.real D).project.length+G.size D+G.size (fun e => D e && !F e)+G.size F =
      2*G.m+2*zeros (surviving F D) t := by
  dsimp only
  have hm : 2*G.m=nsum G.edges (fun _ => 2) := by simp [nsum_const,edges]
  rw [RealCover.project_length,sum_filter,hm]
  unfold zeros size; simp only [← nsum_bool,← nsum_scale,← nsum_add]
  apply nsum_congr; intro e _
  change (if !D e then (coverA F ef t full).multiplicity e else 0)+_+_+_ = _
  rw [coverA_multiplicity]; unfold surviving
  cases D e <;> cases F e <;> cases t.support e <;> rfl

theorem projectedA_budget (sz : SongZhuUnit) {G : Graph} (D F : G.Mask)
    (ef : G.Even F) (ps : List (ZeroBudget G))
    (part : ∀ e, nsum ps (fun p => (p.mask e).toNat)=(F e).toNat)
    (disjoint : ps.Pairwise (fun a b => ∀ e, a.mask e=true → b.mask e=false))
    (good : ∀ p ∈ ps, p.marked=true → G.Repairable D p)
    (q : G.Flow) (ext : ∀ e, F e=false → q.support e=true)
    (bounds : ∀ p ∈ ps, zeros p.mask q ≤ p.ceiling) :
    ∃ A : (G.core D).Cover, (∀ i, A.multiplicity i ≤ 2+(F ((G.realEdges D).get i)).toNat) ∧
      A.length+G.size D+G.size (fun e => D e && !F e)+G.size F+
      2*(ps.filter ZeroBudget.marked).length ≤ 2*G.m+2*nsum ps ZeroBudget.ceiling := by
  obtain ⟨t,exterior,each⟩ := zero_repair_account sz G D ps disjoint good q bounds
  have full (e : G.Edge) (he : F e=false) : t.support e=true := by
    have eq := part e; rw [he] at eq
    have unused (p : ZeroBudget G) (hp : p ∈ ps) : p.mask e=false := by
      have le := nsum_member hp (fun v => (v.mask e).toNat)
      cases h : p.mask e <;> simp_all
    exact (exterior e unused).trans (ext e he)
  have account := projectedA_count D F ef t full
  have sum := nsum_mono each
  rw [nsum_add,nsum_bool] at sum
  have split : nsum ps (fun p => p.realZeros D t)=zeros (surviving F D) t := by
    unfold ZeroBudget.realZeros zeros size
    simp only [← nsum_bool]; rw [nsum_swap]
    apply nsum_congr; intro e _
    cases hd : D e <;> cases z : t.support e <;>
      simp only [surviving,hd,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,
        Bool.toNat_false,nsum_const,Nat.zero_mul,part]
  rw [split] at sum
  refine ⟨((coverA F ef t full).real D).project,?_,by dsimp only at account; omega⟩
  intro i
  let e := (G.realEdges D).get i
  change (coverA F ef t full).multiplicity e≤2+(F e).toNat
  rw [coverA_multiplicity]; cases F e <;> cases t.support e <;> decide

end ShortestCycleCover.Graph
