module

public import HerzogSchonheim.Quadrants

/-! # Two block stabilizers still contain a seven-subgroup moving the rows -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A B C : Subgroup G}

theorem two_blocks (hc : C.index = 9 ∨ C.index = 10) (ha : 7 ∣ C.normalCore.index)
    (x y : G ⧸ C) : ¬7 ∣ (fixingSubgroup G ({x,y} : Set (G ⧸ C))).index := by
  by_cases h : x = y
  · subst y
    have hx : fixingSubgroup G ({x} : Set (G ⧸ C)) = stabilizer G x := by
      ext k
      simp [mem_fixingSubgroup_iff,mem_stabilizer_iff]
    rw [Set.pair_eq_singleton,hx,index_stabilizer_of_transitive]
    change ¬7 ∣ C.index
    omega
  have hp : Nat.Prime 7 := by decide
  obtain ⟨P,_,hg,z,hz⟩ := moving_subgroup hp ha (B := ⊤) (by simp [hp.not_dvd_one])
  have ht := long_transitive hp (primitive_of_active hp ha (by omega) (by omega))
    P hg z hz (by change 7 < C.index;omega) (by change C.index < 2*7;omega)
  have he : Nat.card (G ⧸ C) = C.index := rfl
  have ht' : IsMultiplyPretransitive G (G ⧸ C) 2 :=
    isMultiplyPretransitive_of_le (n := Nat.card (G ⧸ C)-7+1) (by omega) (by omega)
  have hh := ht'.index_of_fixingSubgroup_mul (Set.ncard_pair h)
  rw [he] at hh
  rcases hc with h | h <;> rw [h] at hh <;> norm_num [Nat.factorial] at hh <;> omega

theorem block_orbit (hc : (C.index = 9 ∧ A.index = 16) ∨
    (C.index = 10 ∧ (A.index = 16 ∨ A.index = 18))) (ha : 7 ∣ C.normalCore.index) :
    orbit C (QuotientGroup.mk (1:G) : G ⧸ A) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  by_contra hn
  have hd : Disjoint ((1:G) • (C : Set G)) (g • (A : Set G)) := by
    rw [one_smul]
    apply Set.disjoint_left.mpr
    intro k hk hk'
    apply hn
    refine ⟨⟨k,hk⟩,?_⟩
    change (QuotientGroup.mk (k*1) : G ⧸ A) = QuotientGroup.mk g
    rw [mul_one]
    exact (QuotientGroup.eq.mpr ((mem_leftCoset_iff g).mp hk')).symm
  obtain ⟨j,hj,hjd⟩ := active_partner (by decide : Nat.Prime 7) ha
    (by omega) (by omega) hd (by omega)
  rcases hc with ⟨hc,ha⟩ | ⟨hc,ha | ha⟩ <;> rw [hc] at hj <;> rw [hc,ha] at hjd
  · exact (by decide : ∀ j ∈ Icc 1 (9-7), ¬(9:ℕ).choose j ∣ 16) _ hj hjd
  · exact (by decide : ∀ j ∈ Icc 1 (10-7), ¬(10:ℕ).choose j ∣ 16) _ hj hjd
  exact (by decide : ∀ j ∈ Icc 1 (10-7), ¬(10:ℕ).choose j ∣ 18) _ hj hjd

theorem no_pair_orbit (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hc : (C.index = 9 ∧ A.index = 16) ∨ (C.index = 10 ∧ (A.index = 16 ∨ A.index = 18)))
    (ha : 7 ∣ A.normalCore.index) (h7 : 7 ∣ C.normalCore.index)
    (hle : B ≤ C) (hi : 2*C.index = B.index)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) : False := by
  let x : G ⧸ A := QuotientGroup.mk (1:G)
  let y : G ⧸ C := QuotientGroup.mk (1:G)
  let s := orbit B x
  have h2 : B.relIndex C = 2 := Nat.eq_of_mul_eq_mul_right (show 0 < C.index by omega)
    ((relIndex_mul_index hle).trans hi.symm)
  obtain ⟨u,hu⟩ := transitive_halves hle h2 x (block_orbit hc h7) (intransitive_of_disjoint hd x)
  have hn : Nat.card (G ⧸ A) = 2*s.ncard := by
    have hh := congrArg Set.ncard hu
    rw [Set.ncard_smul_set] at hh
    have he := Set.ncard_add_ncard_compl s
    rw [← show s.ncard = sᶜ.ncard from hh] at he
    omega
  have he : Nat.card (G ⧸ A) = A.index := rfl
  refine no_gap hG (s := s) (by omega) (by omega) hu ?_
  intro g
  let K := fixingSubgroup G ({y,g • y} : Set (G ⧸ C))
  have hk : ¬7 ∣ K.index := two_blocks (by omega) h7 _ _
  obtain ⟨P,hP,hg,z,hz⟩ := moving_subgroup (by decide : Nat.Prime 7) ha hk
  have hy : stabilizer G y = C := stabilizer_quotient _
  have hs : B ≤ stabilizer G s := fun _ h => mem_stabilizer_iff.mpr (smul_orbit (⟨_,h⟩ : B) _)
  have hh (k : G) (h : k • y ∈ ({y,g • y} : Set (G ⧸ C))) : P ≤ stabilizer G (k • s) :=
    lift_pair_fix (by decide : Nat.Prime 7) (by decide) hs (hle.trans hy.ge)
      (by rw [hy,hi]) hg k (fun _ hu => mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff G).mp (hP hu) _ h))
  have h1 := hh 1 (by simp)
  rw [one_smul] at h1
  exact quadrant (Set.ncard_smul_set g s).symm hn h1 (hh g (by simp))
    (moving_large (by decide : Nat.Prime 7) hg hz)

end HerzogSchonheim
