module

public import HerzogSchonheim.CoreFive

/-! # The nine-point action and its lifts to pairs -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G} {a b : G}

theorem nine_partner (ha : A.index = 9) (h7 : 7 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    9 ∣ B.index ∨ 84 ∣ B.index := by
  let X := G ⧸ A
  have hc : Nat.card X = 9 := ha
  have hp : Nat.Prime 7 := by decide
  obtain ⟨P,_,hg,x,hx⟩ := moving_subgroup hp h7 (B := ⊤) (by simp [hp.not_dvd_one])
  have ht : IsMultiplyPretransitive G X 3 := by
    have hh := long_transitive hp (primitive_of_active hp h7 (by omega) (by omega))
      P hg x hx (by change 7 < A.index;omega) (by change A.index < 2*7;omega)
    change IsMultiplyPretransitive G X (Nat.card X - 7 + 1) at hh
    rwa [hc] at hh
  let s := orbit B x
  have he : B ≤ stabilizer G s := fun g h => mem_stabilizer_iff.mpr (smul_orbit (⟨g,h⟩ : B) _)
  have hl : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have hu : s.ncard < 9 := (Set.ncard_lt_card (intransitive_of_disjoint hd x)).trans_eq hc
  by_cases h : Nat.Coprime 9 s.ncard
  · exact .inl (h.dvd_of_dvd_mul_left (hc ▸ orbit_multiple B x))
  have hs : s.ncard = 3 ∨ s.ncard = 6 := (by decide :
    ∀ k ∈ Ico 1 9, ¬Nat.Coprime 9 k → k = 3 ∨ k = 6) _ (mem_Ico.mpr ⟨hl,hu⟩) h
  have hh (t : Set X) (h : B ≤ stabilizer G t) (hk : t.ncard = 3) : 84 ∣ B.index := by
    have hf := index_dvd_of_le h
    rw [index_of_set (by rwa [hk]),hk,hc] at hf
    exact hf
  right
  rcases hs with hs | hs
  · exact hh s he hs
  apply hh sᶜ _ (by rw [Set.ncard_compl,hc,hs])
  intro g h
  apply mem_stabilizer_iff.mpr
  rw [Set.smul_set_compl,mem_stabilizer_iff.mp (he h)]

omit [Finite G] in
theorem disjoint_or_full (B C : Subgroup G) :
    (∃ g : G, Disjoint ((1:G) • (C : Set G)) (g • (B : Set G))) ∨
    orbit C (QuotientGroup.mk (1:G) : G ⧸ B) = Set.univ := by
  by_cases h : ∃ g : G, Disjoint ((1:G) • (C : Set G)) (g • (B : Set G))
  · exact .inl h
  right
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  apply by_contradiction
  intro hn
  apply h
  refine ⟨g,?_⟩
  rw [one_smul]
  apply Set.disjoint_left.mpr
  intro k hk hk'
  apply hn
  refine ⟨⟨k,hk⟩,?_⟩
  change (QuotientGroup.mk (k*1) : G ⧸ B) = QuotientGroup.mk g
  rw [mul_one]
  exact (QuotientGroup.eq.mpr ((mem_leftCoset_iff g).mp hk')).symm

theorem eighteen_partner (h : A ≤ C) (ha : A.index = 18) (hc : C.index = 9)
    (h7 : 7 ∣ A.normalCore.index) (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    9 ∣ B.index ∨ 2 ∣ B.index := by
  rcases disjoint_or_full B C with ⟨g,hg⟩ | ht
  · exact (nine_partner hc (active_pair_blocks h (by omega) h7) hg).imp_right
      (dvd_trans (by decide : 2 ∣ 84))
  have h2 : A.relIndex C = 2 := Nat.eq_of_mul_eq_mul_right (show 0 < C.index by omega)
    ((relIndex_mul_index h).trans (by omega))
  let x : G ⧸ B := QuotientGroup.mk (1:G)
  obtain ⟨u,hu⟩ := transitive_halves h h2 x ht (intransitive_of_disjoint hd.symm x)
  have he := congrArg Set.ncard hu
  rw [Set.ncard_smul_set] at he
  right
  exact ⟨(orbit A x).ncard,by
    change Nat.card (G ⧸ B) = _
    have := Set.ncard_add_ncard_compl (orbit A x)
    omega⟩

end HerzogSchonheim
