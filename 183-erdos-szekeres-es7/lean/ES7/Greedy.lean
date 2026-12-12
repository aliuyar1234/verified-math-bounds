import ES7.Count

/-! Right-to-left insertion. A rejected point keeps an actual cup in the final retained set. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R T : Finset ℝ}

/-- The five companions of each point of R are retained. R may be thinned. -/
structure Witnesses (F : Frame S) (K R : Finset ℝ) : Prop where
  bal : F.Balanced K
  sub : R ⊆ F.Q
  disj : Disjoint K R
  cup : ∀ x ∈ R, F.Starts true (insert x K) 6 x

theorem Witnesses.subset (w : F.Witnesses K R) (sub : T ⊆ R) : F.Witnesses K T :=
  ⟨w.bal,Subset.trans sub w.sub,w.disj.mono_right sub,fun x hx => w.cup x (sub hx)⟩

theorem Witnesses.full (w : F.Witnesses K R) (x : ℝ) (hx : x ∈ R) :
    F.Starts true F.Q 6 x :=
  (w.cup _ hx).mono (insert_subset (w.sub hx) w.bal.1)

theorem Witnesses.no_cap_end (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (x : ℝ) (hx : x ∈ R) : ¬ F.Ends false F.Q 5 x := by
  intro h
  have j := junction gp Subset.rfl (by decide : 2 ≤ 5) (by decide : 2 ≤ 6) h (w.full x hx)
  exact j.elim (no_six_cap avoid Subset.rfl) (no_seven avoid Subset.rfl)

theorem Witnesses.no_cap (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : ¬ F.Has false R 5 := by
  intro h
  obtain ⟨x,hx,e⟩ := h.ends (by decide)
  exact w.no_cap_end gp avoid x hx (e.mono w.sub)

theorem greedy (F : Frame S) (avoid : ¬ HasHeptagon S) (T : Finset ℝ) (sub : T ⊆ F.Q) :
    ∃ K R, F.Witnesses K R ∧ K ∪ R = T := by
  classical
  induction T using Finset.induction_on_min with
  | empty =>
    refine ⟨∅,∅,⟨⟨empty_subset _,?_⟩,empty_subset _,by simp,by simp⟩,by simp⟩
    rintro c ⟨U,hu,hc,_⟩
    simp [subset_empty.mp hu] at hc
  | insert x T lt ih =>
    have ts := Subset.trans (subset_insert x T) sub
    have xq := sub (mem_insert_self _ _)
    obtain ⟨K,R,w,hkr⟩ := ih ts
    have kt : K ⊆ T := hkr ▸ subset_union_left
    have rt : R ⊆ T := hkr ▸ subset_union_right
    have nk : x ∉ K := fun h => (lt x (kt h)).false
    have nr : x ∉ R := fun h => (lt x (rt h)).false
    by_cases h : F.Has true (insert x K) 6
    · have hnew : F.Starts true (insert x K) 6 x := by
        obtain ⟨U,hu,hc,hch⟩ := h
        have xu : x ∈ U := by
          by_contra hn
          exact w.bal.2 true ⟨U, fun i hi => (mem_insert.mp (hu hi)).resolve_left
            (fun he => hn (he ▸ hi)),hc,hch⟩
        exact ⟨U,hu,hc,hch,xu,fun i hi => (mem_insert.mp (hu hi)).elim
          (·.ge) (fun ik => (lt _ (kt ik)).le)⟩
      refine ⟨K,insert x R,⟨w.bal,insert_subset xq w.sub,
        disjoint_insert_right.mpr ⟨nk,w.disj⟩,?_⟩,by rw [union_insert,hkr]⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hnew
      exact w.cup _ hi
    have ks := insert_subset xq w.bal.1
    refine ⟨insert x K,R,⟨⟨ks,?_⟩,w.sub,disjoint_insert_left.mpr ⟨nr,w.disj⟩,?_⟩,
      by rw [insert_union,hkr]⟩
    · rintro (_|_)
      · exact no_six_cap avoid ks
      exact h
    intro i hi
    exact (w.cup i hi).mono (insert_subset_insert i (subset_insert _ _))

/-- The two geometric estimates needed after right-to-left insertion. -/
def RejectionBound (F : Frame S) : Prop := ∀ K R, F.Witnesses K R → R.card ≤ 24

theorem count_avoiding (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (t : F.Terminal) (r : F.RejectionBound) : S.card ≤ 71 := by
  obtain ⟨K,R,w,hkr⟩ := greedy F avoid F.Q Subset.rfl
  have k := balanced_bound gp t w.bal
  have j := r K R w
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

end ES7.Frame
