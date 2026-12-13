module

public import HerzogSchonheim.Hard360
public import HerzogSchonheim.Table360

/-! # The finite comparison of Theorem 10 from the subgroup order restrictions -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
universe u v
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {c : Box}
    {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

def Links (c : Box) : Prop :=
  ∀ a ∈ deg360, ∀ b ∈ deg360, enc 5 a ∣ enc 5 b → Implies c b a

theorem links_theta (n : ℕ) : Links (theta n) := by
  intro a ha b hb h
  rcases links360 _ ha _ hb h with ⟨hl,hu,hd⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun x => pass_dvd hl hu hd x
  all_goals exact theta_implies n (by decide) (by decide) (by decide +kernel)

theorem links_psi (n : ℕ) : Links (psi n) := by
  intro a ha b hb h
  rcases links360 _ ha _ hb h with ⟨hl,hu,hd⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fun x => pass_dvd hl hu hd x
  all_goals exact psi_implies n (by decide) (by decide) (by decide +kernel)

private theorem hard_valid (hg : Nat.card G = 360) (hc : Scheme c (Nat.card G)) (hf : NoHalf G)
    (hl : Links c) (hL : ∀ i ∈ S, (H i).index ∈ deg360)
    (h : hard360 (S.image fun i => (H i).index)) : Valid c H g S := by
  obtain ⟨a,ha,b,hb,d,hd,shape,he⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
  have card (u : ι) : 360 / (H u).index = Nat.card (H u) := by
    conv_lhs => rw [← hg,← (H u).card_mul_index]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  simp_rw [card] at shape
  have cover (T : Finset ι) (hT : T ⊆ S) (hsub : S.image (fun i => (H i).index) ⊆
      T.image (fun i => (H i).index)) (h : Valid c H g T) : Valid c H g S := by
    refine h.include hT ?_
    intro x hx
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (hsub (mem_image.mpr ⟨x,hx,rfl⟩))
    exact ⟨y,hy,by rw [hy'];exact fun _ => id⟩
  rcases he with he | ⟨e,he,eq,hn,hs,u,hu,hd,h1,h2,hb⟩
  · exact cover {k,j,i} (insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hi)))
      (by rw [he];simp only [image_insert,image_singleton,subset_iff,mem_insert,mem_singleton];tauto) (three_valid hc hf H g shape)
  obtain ⟨l,hl',rfl⟩ := mem_image.mp he
  rw [card] at hn
  simp_rw [card] at hs hb
  have hh : ∃ t ∈ ({k,j,i} : Finset ι), Implies c u (H t).index := by
    rcases h2 with h | h | h
    · exact ⟨i,by simp,hl _ (hL _ hi) _ hu h⟩
    · exact ⟨j,by simp,hl _ (hL _ hj) _ hu h⟩
    exact ⟨k,by simp,hl _ (hL _ hk) _ hu h⟩
  obtain ⟨t,ht,ht'⟩ := hh
  refine cover {l,k,j,i} (insert_subset hl' (insert_subset hk (insert_subset hj
    (singleton_subset_iff.mpr hi)))) ?_ (four_valid hg hc hf H g shape hn hs ht
      (by rwa [hg]) (hl _ (hL _ hl') _ hu h1) ht' (by rwa [hg]))
  rw [eq]
  simp only [image_insert,image_singleton,subset_iff,mem_insert,mem_singleton];tauto

theorem comparison360 (hg : Nat.card G = 360) (hc : Scheme c (Nat.card G)) (hf : NoHalf G)
    (hl : Links c) (list : ∀ A : Subgroup G, A ≠ ⊤ → A.index ∈ deg360) :
    Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  intro I T H g
  rw [reward_unit]
  change Valid c H g T
  by_cases hall : ∀ i ∈ T, H i ≠ ⊤
  swap
  · push Not at hall
    obtain ⟨i,hi,he⟩ := hall
    refine (Valid.single hc H g i).include (singleton_subset_iff.mpr hi) ?_
    intro j _
    refine ⟨i,mem_singleton_self _,?_⟩
    rw [he,Subgroup.index_top]
    exact fun x => pass_dvd (by decide) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (one_dvd _) x
  have hL : ∀ i ∈ T, (H i).index ∈ deg360 := fun i h => list _ (hall i h)
  clear hall
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let d := fun i => (H i).index
    by_cases h : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ enc 5 (d i) ∣ enc 5 (d j)
    · obtain ⟨i,hi,j,hj,hij,h⟩ := h
      have hh := ih (T.erase j) (erase_ssubset hj) (fun k hk => hL k (mem_of_mem_erase hk))
      refine hh.include (erase_subset _ _) ?_
      intro k hk
      by_cases he : k = j
      · subst k
        exact ⟨i,mem_erase.mpr ⟨hij,hi⟩,hl _ (hL i hi) _ (hL j hj) h⟩
      exact ⟨k,mem_erase.mpr ⟨he,hk⟩,fun _ => id⟩
    push Not at h
    have hin : Set.InjOn d T := fun i hi j hj e => by
      by_contra hn
      exact h i hi j hj hn (by rw [e])
    have hsub := mem_gather deg360 (T.image d)
      (by rintro _ he;obtain ⟨i,hi,rfl⟩ := mem_image.mp he;exact hL _ hi) (by
        intro a ha b hb hn
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        have hne : i ≠ j := fun e => hn (congrArg d e)
        exact ⟨h i hi j hj hne,h j hj i hi hne.symm⟩)
    rcases table360 _ hsub with h1 | easy | hard
    · rw [card_image_of_injOn hin] at h1
      rcases T.eq_empty_or_nonempty with h0 | h0
      · simp [Valid,h0,density,avg_const,flag]
      obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm h1 (card_pos.mpr h0))
      exact Valid.single hc _ _ _
    · obtain ⟨a,ha,b,hb,u,hu,hu',h1,h2,h3⟩ := easy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have he : (T.image d).erase (d i) = (T.erase i).image d := by
        ext t
        simp only [mem_erase,mem_image]
        constructor
        · rintro ⟨hne,j,hj,rfl⟩
          exact ⟨j,⟨fun e => hne (congrArg d e),hj⟩,rfl⟩
        rintro ⟨j,⟨hne,hj⟩,rfl⟩
        exact ⟨fun e => hne (hin hj hi e),j,hj,rfl⟩
      rw [he] at hb h3
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      rw [sum_image (hin.mono (show (↑(T.erase i) : Set I) ⊆ T from erase_subset _ _))] at h3
      have hh := ih (T.erase i) (erase_ssubset hi) (fun k hk => hL k (mem_of_mem_erase hk))
      have hu'' := hh.insert_of_budget hc (i := i) hj (by rwa [hg] : u ∣ Nat.card G)
        (hl _ (hL _ hi) u hu h1) (hl _ (hL _ (mem_of_mem_erase hj)) u hu h2) (by rw [hg];exact h3)
      rwa [insert_erase hi] at hu''
    exact hard_valid hg hc hf hl hL hard

end HerzogSchonheim.Exponents
