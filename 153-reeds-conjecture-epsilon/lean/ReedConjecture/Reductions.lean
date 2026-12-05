import ReedConjecture.Transfer
namespace Reed.Transfer
open Classical
noncomputable section
attribute [local instance] propDecidable

theorem colourable_mono {G : Graph} {k l : Nat} (h : k ≤ l) (c : colourable G k) : colourable G l := by
  obtain ⟨f,range,proper⟩ := c
  exact ⟨f,fun x hx => Nat.lt_of_lt_of_le (range x hx) h,proper⟩

private theorem subset_sublist {s xs : List Nat} (h : s ∈ subsets xs) : s.Sublist xs := by
  induction xs generalizing s with
  | nil => simp [subsets] at h; simp [h]
  | cons x xs ih =>
    rw [subsets,List.mem_append] at h
    rcases h with old | new
    · exact .cons _ (ih old)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp new
      exact .cons_cons _ (ih ht)

private theorem max_member (a : Nat) (xs : List Nat) (b : Nat) (h : b ∈ xs) :
    b ≤ xs.foldl max a := by
  have aux (c : Nat) (ys : List Nat) : c ≤ ys.foldl max c := by
    induction ys generalizing c with
    | nil => exact Nat.le_refl _
    | cons y ys ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right ..) (aux _ _)
    · exact ih _ hx

private theorem max_upper (xs : List Nat) (a D : Nat) (ha : a ≤ D) (hs : ∀ x ∈ xs, x ≤ D) :
    xs.foldl max a ≤ D := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (Nat.max_le.mpr ⟨ha,hs x (.head _)⟩) (fun y hy => hs y (.tail _ hy))

theorem clique_le_delta (G : Graph) : omegaG G ≤ delta G+1 := by
  apply max_upper _ _ _ (Nat.zero_le _)
  intro k hk
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hk
  obtain ⟨inSubs,adj⟩ := List.mem_filter.mp hs
  have sub := subset_sublist inSubs
  have nd := sub.nodup (List.nodup_range (n := G.order))
  cases s with
  | nil => exact Nat.zero_le _
  | cons x s =>
    have hx := sub.subset (.head _)
    have h := (List.pairwise_cons.mp (of_decide_eq_true adj)).1
    have le := (List.nodup_cons.mp nd).2.length_le_of_subset (l₂ := neighbors G x)
      (fun y hy => List.mem_filter.mpr ⟨sub.subset (.tail _ hy),by simpa using h y hy⟩)
    have deg := max_member 0 _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩ :
      (neighbors G x).length ∈ (verts G).map fun v => (neighbors G v).length)
    change s.length+1 ≤ delta G+1
    exact Nat.add_le_add_right (Nat.le_trans le deg) 1

/-- The large-clique branch of A follows from the named published input. -/
theorem theoremA_largeClique (A : AnalyticTransferAssumptions) :
    ∃ D₀ : Nat, ∀ G : Graph, D₀ ≤ delta G → 10^9*(delta G+1-omegaG G) < delta G+1 →
    colourable G ((209*(delta G+1)+41*omegaG G+249)/250) := by
  obtain ⟨D₀,h⟩ := A.reedLargeClique
  refine ⟨D₀,fun G hd near => colourable_mono ?_ (h G hd near)⟩
  have := clique_le_delta G
  omega

/-- A homomorphism pulls a proper colouring of the host back to the original graph. -/
def mapsTo (G Y : Graph) :=
  ∃ g : Nat → Nat, (∀ x ∈ verts G, g x ∈ verts Y) ∧
    ∀ x ∈ verts G, ∀ y ∈ verts G, G.adj x y → Y.adj (g x) (g y)

theorem pullback {G Y : Graph} (map : mapsTo G Y) {k : Nat} (proper : colourable Y k) :
    colourable G k := by
  obtain ⟨g,gr,edges⟩ := map
  obtain ⟨f,fr,fc⟩ := proper
  exact ⟨f ∘ g,fun x hx => fr _ (gr x hx),fun x hx y hy a => fc _ (gr x hx) _ (gr y hy) (edges _ hx _ hy a)⟩

/-- The remaining sparse proof must produce offer validity and the displayed uniform
neighbourhood bound. Neither premise is a field of the transfer structure. -/
theorem sparse_reduction (A : AnalyticTransferAssumptions) (s b : Rat)
    (fs : List Column) (offers : ∀ f ∈ fs, validOffer f)
    (localBound : ∀ ε : Rat, 0 < ε → ∃ D₀ : Nat, ∀ G : Graph, D₀ ≤ delta G → sparse G s →
      ∃ (Y : Graph) (b' : Rat), mapsTo G Y ∧ (∀ v ∈ verts Y, (neighbors Y v).length = delta G) ∧
        0 ≤ b' ∧ b' ≤ 1 ∧ b-ε ≤ b' ∧ initialBound Y (delta G) fs b') : TheoremB s b := by
  intro η ηpos
  have hη : 0 < η/2 := by grind
  obtain ⟨d₁,h⟩ := A.appendixC fs offers (η/2) hη
  obtain ⟨d₂,profile⟩ := localBound (η/2) hη
  refine ⟨max d₁ d₂,?_⟩
  intro G large hs
  have ⟨d1,d2⟩ := Nat.max_le.mp large
  obtain ⟨Y,b',hom,reg,low,high,approx,stats⟩ := profile G d2 hs
  have color := h Y (delta G) b' d1 reg low high stats
  apply colourable_mono _ (pullback hom color)
  apply Int.toNat_le_toNat
  apply Rat.floor_monotone
  have nonneg : 0 ≤ (delta G:Rat) := Rat.natCast_nonneg
  exact Rat.mul_le_mul_of_nonneg_right (by grind) nonneg
end
end Reed.Transfer
