module

public import HerzogSchonheim.HalfOrbit
import all HerzogSchonheim.HalfOrbit
import all HerzogSchonheim.DoublePartner

/-! # The subgroups of indices 14 and 18 preserve pairs of complementary halves -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

theorem half_blocks (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (h : (A.index = 8 ∧ B.index = 14) ∨ (A.index = 16 ∧ B.index = 18))
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    ∃ C : Subgroup G, B ≤ C ∧ A.normalCore ≤ C ∧ 2*C.index = B.index := by
  obtain ⟨r,t,hr,ht,hc,ha,hb⟩ : ∃ r t : ℕ, (r = 4 ∨ r = 8) ∧ ¬2 ∣ t ∧
      r.Coprime t ∧ A.index = 2*r ∧ B.index = 2*t := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨4,7,by decide,by decide,by decide,h1,h2⟩
    exact ⟨8,9,by decide,by decide,by decide,h1,h2⟩
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  let s := orbit B x
  have hx : Nat.card X = 2*r := ha
  have he : s.ncard = r := (half_eq hx hb x (intransitive_of_disjoint hd x)).resolve_right
    (not_not.mpr hc)
  let W := stabilizer G s
  have hw : B ≤ W := fun g hg => mem_stabilizer_iff.mpr (smul_orbit (⟨g,hg⟩ : B) _)
  let C := stabilizer G ({s,sᶜ} : Set (Set X))
  have hl : W ≤ C := fun _ h => stab_split (.inl (mem_stabilizer_iff.mp h))
  have hn : C ≠ ⊤ := split_proper (fun U hu => (by decide : 2 < 7).trans_le (hG U hu))
    s (by omega) (by omega)
  have hmin := hG C hn
  have hmw : 7 ≤ W.index := hG W (fun e => hn (top_unique (e.ge.trans hl)))
  have hew : W.index = B.index := by
    have hu := index_dvd_of_le hw
    have hn' := in_fixed_set (show W ≤ stabilizer G s from le_rfl) (show x ∈ s from mem_orbit_self _)
    have hB : orbit B x ⊆ orbit W x := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨_,hw g.property⟩,rfl⟩
    have hor : orbit W x = s := Set.Subset.antisymm hn' hB
    have hv := orbit_multiple W x
    rw [hor,he,hx,mul_comm 2 r,Nat.mul_dvd_mul_iff_left (by omega : 0 < r)] at hv
    have test : ∀ m ∈ Finset.range 19, 7 ≤ m → 2 ∣ m → ∀ l ∈ [14,18], m ∣ l → m = l := by decide
    exact test _ (Finset.mem_range.mpr (by have := Nat.le_of_dvd (show 0 < B.index by omega) hu;omega))
      hmw hv _ (by simp;omega) hu
  obtain ⟨g,hg⟩ := complement_half hr ht hx he (hew.trans hb)
  have hlt : W < C := lt_of_le_not_ge hl (by
    intro hcw
    have hh : g • s = s := mem_stabilizer_iff.mp (hcw (stab_split (.inr hg)))
    have hh' : s = sᶜ := hh.symm.trans hg
    exact (show x ∈ sᶜ from hh' ▸ (show x ∈ s from mem_orbit_self _)) (mem_orbit_self _))
  refine ⟨C,hw.trans hl,?_,?_⟩
  · have hb' : A.normalCore ≤ W := by
      rw [A.normalCore_eq_ker]
      intro k hk
      have hfix (y : X) : k • y = y := Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y
      apply mem_stabilizer_iff.mpr
      change (fun y => k • y) '' s = s
      simp [hfix]
    exact hb'.trans hl
  have hd' := index_dvd_of_le (hw.trans hl)
  have hu := index_strictAnti hlt
  have test : ∀ m ∈ Finset.range 19, 7 ≤ m → ∀ k ∈ [14,18], m ∣ k → m < k → 2*m = k := by decide
  exact test C.index (Finset.mem_range.mpr (by omega)) hmin _ (by simp;omega) hd' (by omega)

theorem eight_fourteen (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 8) (hb : B.index = 14) (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    ∃ C : Subgroup G, B ≤ C ∧ C.index = 7 ∧ ¬5 ∣ C.normalCore.index := by
  obtain ⟨C,hBC,hC,hidx⟩ := half_blocks hG (.inl ⟨ha,hb⟩) hd
  refine ⟨C,hBC,by omega,?_⟩
  intro h5
  have hh := h5.trans (index_dvd_of_le (normal_le_normalCore.mpr hC))
  obtain ⟨j,hj,hjd⟩ := active_partner (by decide : Nat.Prime 5) hh (by omega) (by omega)
    hd (by rw [hb];decide)
  rw [ha] at hj
  rw [ha,hb] at hjd
  exact (by decide : ∀ j ∈ Finset.Icc 1 (8-5), ¬(8:ℕ).choose j ∣ 14) j hj hjd

end HerzogSchonheim
