module

public import HerzogSchonheim.FiveCuts
public import HerzogSchonheim.Minima

/-! # A common list of indices for disjoint partners in degree fifteen -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    {A B : Subgroup G}

theorem cut_pair (P : Sylow 5 G) (hc : Nat.card X = 15) {a b : ℕ} (h : a ≠ b) :
    (cutsAt P X a).ncard + (cutsAt P X b).ncard ≤ 3 := by
  have hd : Disjoint (cutsAt P X a) (cutsAt P X b) :=
    Set.disjoint_left.mpr fun _ hy hz => h (hy.2.symm.trans hz.2)
  rw [← Set.ncard_union_eq hd]
  exact (Set.ncard_le_ncard (Set.union_subset (fun _ hx => hx.1) (fun _ hx => hx.1))).trans (cuts_three P hc)

omit [Finite G] [Finite X] [IsPretransitive G X] in
theorem cut_disjoint (P : Sylow 5 G) (X : Type*) [MulAction G X] {a b : ℕ} (h : a ≠ b) :
    Disjoint (cutsAt P X a) (cutsAt P X b) :=
  Set.disjoint_left.mpr fun _ hy hz => h (hy.2.symm.trans hz.2)

theorem cut_full (P : Sylow 5 G) (hc : Nat.card X = 15) {a b : ℕ} (h : a ≠ b)
    (hu : 3 ≤ (cutsAt P X a).ncard + (cutsAt P X b).ncard) {k : ℕ}
    (hk : 0 < (cutsAt P X k).ncard) : k = a ∨ k = b := by
  have he : cutsAt P X a ∪ cutsAt P X b = cuts P X := by
    refine Set.eq_of_subset_of_ncard_le (Set.union_subset (fun _ hx => hx.1) (fun _ hx => hx.1)) ?_
    rw [Set.ncard_union_eq (cut_disjoint P X h)]
    exact (cuts_three P hc).trans hu
  obtain ⟨s,hs⟩ := (Set.ncard_pos (Set.toFinite _)).mp hk
  exact Or.imp (fun ha => hs.2.symm.trans ha.2) (fun hb => hs.2.symm.trans hb.2)
    (show s ∈ cutsAt P X a ∪ cutsAt P X b by rw [he];exact hs.1)

def FitsCut (P : Sylow 5 G) (X : Type*) [MulAction G X] (k : ℕ) :=
  19 ≤ k ∧ 3 ∣ k ∧ ¬5 ∣ k ∧ Smooth235 k ∧ k%5 ≤ (cutsAt P X k).ncard

theorem fifteen_cut (P : Sylow 5 G) (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (ha : A.index = 15) (hs : Smooth235 A.normalCore.index)
    {a b : G} (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) (hb : ¬5 ∣ B.index) :
    ∃ k, FitsCut P (G ⧸ A) k ∧ k ∣ B.index := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have hc : Nat.card X = 15 := ha
  have hp := orbit_multiple B x
  rw [hc] at hp
  have hv := ((by decide : Nat.Prime 5).dvd_mul.mp ((by decide : 5 ∣ 15).trans hp)).resolve_right hb
  have hu := (Set.ncard_lt_card (intransitive_of_disjoint hd x)).trans_eq hc
  have hl : 0 < (orbit B x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  obtain ⟨s,hh,hi⟩ : ∃ s : Set X, s.ncard = 5 ∧ B ≤ stabilizer G s := by
    by_cases h : (orbit B x).ncard = 5
    · exact ⟨orbit B x,h,fun g hg => mem_stabilizer_iff.mpr (smul_orbit (⟨g,hg⟩ : B) x)⟩
    refine ⟨(orbit B x)ᶜ,by rw [Set.ncard_compl,hc];omega,fun g hg => mem_stabilizer_iff.mpr ?_⟩
    rw [Set.smul_set_compl,show g • orbit B x = orbit B x from smul_orbit (⟨g,hg⟩ : B) x]
  let D := stabilizer G s
  have hD : A.normalCore ≤ D := by
    rw [A.normalCore_eq_ker]
    intro g hg
    have hfix (y : X) : g • y = y := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) y
    apply mem_stabilizer_iff.mpr
    change (fun y => g • y) '' s = s
    simp [hfix]
  have h5 : ¬5 ∣ D.index := fun h => hb (h.trans (index_dvd_of_le hi))
  obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < s.ncard by omega)
  have ht := orbit_multiple D y
  rw [hc] at ht
  have hle : orbit D y ⊆ s := by
    rintro _ ⟨g,rfl⟩
    exact (mem_stabilizer_iff.mp g.property) ▸ Set.smul_mem_smul_set (a := g.val) hy
  have ho : (orbit D y).ncard = 5 := by
    have hq := (Set.ncard_le_ncard hle).trans_eq hh
    have hq' := ((by decide : Nat.Prime 5).dvd_mul.mp ((by decide : 5 ∣ 15).trans ht)).resolve_right h5
    have hl := Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y,mem_orbit_self _⟩) hq'
    omega
  rw [ho] at ht
  have hq : Smooth235 D.normalCore.index := fun q hq h => hs q hq
    (h.trans (index_dvd_of_le (normal_le_normalCore.mpr hD)))
  have h7 (V : Subgroup G) (h : V ≠ ⊤) : 7 ≤ V.index := (by decide : 7 ≤ 8).trans (hG V h)
  have h9 : D.index ≠ 9 := fun h => by have := hq 7 (by decide) (nine_active h7 h);omega
  have h12 : D.index ≠ 12 := fun h => by have := hq 11 (by decide) (twelve_eleven h7 h);omega
  have h18 : D.index ≠ 18 := fun h => eighteen_active h7 h hq
  have hm := hG D (by intro h;rw [h,index_top] at ht;contradiction)
  exact ⟨D.index,⟨by omega,by omega,h5,fun q hp h => hs q hp (h.trans (index_dvd_of_le hD)),
    cuts_mod P hh⟩,index_dvd_of_le hi⟩

end HerzogSchonheim.Exponents
