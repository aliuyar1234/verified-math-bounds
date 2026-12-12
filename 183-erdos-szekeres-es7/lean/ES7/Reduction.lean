import ES7.Cases

noncomputable section
namespace ES7
namespace Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ}

/-- The exact terminal pattern. Either orientation can be read backward. -/
def T24Pattern (F : Frame S) (K W : Finset ℝ) (c : Bool) (x : ℝ) : Prop :=
  F.Balanced K ∧ W ⊆ K ∧ W.card = 24 ∧ ¬ F.Has (!c) W 5 ∧ x ∈ W ∧
  (((∀ y ∈ W, y ≤ x) ∧ F.Starts c K 5 x) ∨ ((∀ y ∈ W, x ≤ y) ∧ F.Ends c K 5 x))

theorem terminal_of_exact (excl : ∀ K W c x, ¬ F.T24Pattern K W c x) : F.Terminal := by
  intro K bal W sub c no x hx hcase
  by_contra! h
  obtain ⟨U,hu,uw,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; decide : ({x} : Finset ℝ).card ≤ 24) h
  refine excl K U c x ⟨bal,Subset.trans uw sub,sz,fun hp => no (hp.mono uw),
    singleton_subset_iff.mp hu,?_⟩
  rcases hcase with ⟨mx,st⟩ | ⟨mn,ed⟩
  · exact .inl ⟨fun _ hi => mx _ (uw hi),st⟩
  exact .inr ⟨fun _ hi => mn _ (uw hi),ed⟩

/-- At most four deletions leave a six-cup-free set. -/
theorem four_deletions (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) :
    ∃ U ⊆ R, ¬ F.Has true U 6 ∧ R.card ≤ U.card + 4 := by
  have ss : F.endpoints R ⊆ R := fun _ h => (mem_endpoints.mp h).1
  by_cases few : (F.endpoints R).card ≤ 4
  · refine ⟨_,sdiff_subset,F.remaining R,?_⟩
    rw [card_sdiff_of_subset ss]
    omega
  obtain ⟨a,ha,ma⟩ := exists_min_image (F.endpoints R) id (card_pos.mp (by omega))
  obtain ⟨b,hb,ab,mb⟩ := second ha (by omega) ma
  have late : ∃ z ∈ R, b < z := by
    by_contra! mx
    have le : F.endpoints R ⊆ ({a,b} : Finset ℝ) := by
      intro i hi
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr fun ne => (mx i (ss hi)).antisymm (mb i hi ne)
    have h := card_le_card le
    rw [card_pair ab.ne] at h
    omega
  obtain ⟨z,hz,bz⟩ := late
  refine ⟨R.filter (· < a),filter_subset _ _,?_,prefix_size w gp avoid ha hb ab mb hz bz⟩
  intro h
  obtain ⟨i,hi,e⟩ := h.ends (by decide)
  exact (mem_filter.mp hi).2.not_ge
    (ma i (mem_endpoints.mpr ⟨(mem_filter.mp hi).1,e.mono (filter_subset _ _)⟩))

theorem avoiding_bound (F : Frame S) (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) :
    S.card ≤ 110 := by
  obtain ⟨K,R,w,hkr⟩ := greedy F avoid F.Q Subset.rfl
  obtain ⟨U,ur,no,le⟩ := four_deletions w gp avoid
  have hk : K.card ≤ 70 := cup_cap gp w.bal.1 4 4 (w.bal.2 true) (w.bal.2 false)
  have hu : U.card ≤ 35 := cup_cap gp (Subset.trans ur w.sub) 4 3 no
    (fun h => w.no_cap gp avoid (h.mono ur))
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

theorem avoiding_bound_of_terminal (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (term : F.Terminal) : S.card ≤ 74 := by
  obtain ⟨K,R,w,hkr⟩ := greedy F avoid F.Q Subset.rfl
  obtain ⟨U,ur,no,le⟩ := four_deletions w gp avoid
  have hk := balanced_bound gp term w.bal
  have hu := (w.subset ur).truncation gp avoid term no
  have eq := F.size
  rw [← hkr,card_union_of_disjoint w.disj] at eq
  omega

theorem rejection_of_cases (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)
    (term : F.Terminal)
    (exF : ∀ K W e, 3 ≤ (F.high W).card → ¬ F.ForbiddenF K W e)
    (exJ : ∀ K W a b z, 1 ≤ (F.high W).card → ¬ F.ForbiddenJ K W a b z) :
    F.RejectionBound := by
  intro K R w
  by_contra! big
  obtain ⟨X,hx,sz⟩ := exists_subset_card_eq (show 25 ≤ R.card from big)
  rcases split_cases (w.subset hx) gp avoid term sz with ⟨W,e,pat⟩ | ⟨W,a,b,z,pat⟩
  · have h := high_count pat.1 gp avoid (subset_insert e W)
    rw [pat.2.1] at h
    exact exF K W e (by omega) pat
  have h := high_count pat.1 gp avoid (show W ⊆ insert a (insert b (insert z W)) from
    Subset.trans (subset_insert _ _) (Subset.trans (subset_insert _ _) (subset_insert _ _)))
  rw [pat.2.1] at h
  exact exJ K W a b z (by omega) pat

end Frame

/-- A certificate-independent consequence of the geometric argument. -/
theorem convex_seven_of_111 (S : Finset (ℝ × ℝ)) (size : 111 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S := by
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  by_contra no
  have bound := F.avoiding_bound gp no
  omega

end ES7
