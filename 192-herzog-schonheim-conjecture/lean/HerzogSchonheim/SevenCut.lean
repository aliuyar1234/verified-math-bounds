module

public import HerzogSchonheim.CubeFactor
import all HerzogSchonheim.DoublePartner

/-! # The common even divisor for partners of a fourteen-point action -/

public section
namespace HerzogSchonheim
open Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

theorem fourteen_cut (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (ha : A.index = 14) :
    ∃ B C : Subgroup G, A.normalCore ≤ B ∧ B ≤ C ∧ C ≠ ⊤ ∧ C.index ≡ 1 [MOD 7] ∧
      (B.index = C.index ∨ B.index = 2*C.index) ∧
      (∃ g : G, Disjoint ((1:G) • (B : Set G)) (g • (A : Set G))) ∧
      ∀ (D : Subgroup G) (a b : G), Disjoint (a • (A : Set G)) (b • (D : Set G)) →
        ¬7 ∣ D.index → B.index ∣ D.index := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := Classical.arbitrary _
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  let s := orbit P x
  have hc : Nat.card X = 2*7 := ha
  have hs : s.ncard = 7 := sylow_double (by decide) hc P x
  let C := stabilizer G ({s,sᶜ} : Set (Set X))
  let B := stabilizer G s
  have ht : B ≤ C := fun _ h => stab_split (.inl (mem_stabilizer_iff.mp h))
  refine ⟨B,C,?_,ht,split_proper (fun U h => lt_of_lt_of_le (by decide) (hG U h))
    s (by omega) (by omega),over_normalizer P (nor_split (by decide) hc P x),?_,?_,?_⟩
  · rw [A.normalCore_eq_ker]
    intro g hg
    have hfix (y : X) : g • y = y := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) y
    apply mem_stabilizer_iff.mpr
    change (fun y => g • y) '' s = s
    simp [hfix]
  · have hsub : orbit C s ⊆ ({s,sᶜ} : Set (Set X)) := by
      rintro _ ⟨g,rfl⟩
      have hh := mem_stabilizer_iff.mp g.property
      exact hh ▸ Set.smul_mem_smul_set (a := g.val) (Set.mem_insert _ _)
    have hle : B.relIndex C ≤ 2 := by
      rw [relIndex,show B = stabilizer G s from rfl,stabilizer_subgroupOf,index_stabilizer]
      have hs' : s ≠ sᶜ := fun e => (show x ∈ sᶜ from e ▸ (show x ∈ s from mem_orbit_self _)) (mem_orbit_self _)
      exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair hs')
    have hp : 0 < B.relIndex C := Nat.pos_of_ne_zero index_ne_zero_of_finite
    rw [← relIndex_mul_index ht]
    rcases (by omega : B.relIndex C = 1 ∨ B.relIndex C = 2) with h|h <;> simp [h]
  · rcases disjoint_or_full A B with h|h
    · exact h
    have he : orbit B x ⊆ s := by
      rintro _ ⟨g,rfl⟩
      exact (mem_stabilizer_iff.mp g.property) ▸ Set.smul_mem_smul_set
        (a := g.val) (show x ∈ s from mem_orbit_self _)
    have hh := Set.ncard_le_ncard he
    rw [show orbit B x = Set.univ from h,Set.ncard_univ,hc,hs] at hh
    omega
  intro D a b hdis hd
  obtain ⟨Q,hQ⟩ := sylow_of_index hd
  obtain ⟨g,rfl⟩ := exists_smul_eq G P Q
  have he : g • s = orbit D (g • x) := Set.eq_of_subset_of_ncard_le
    (conj_orbit_le P g x hQ) (by rw [Set.ncard_smul_set,hs,
      double_orbit (by decide : Nat.Prime 7) hc hd _ (intransitive_of_disjoint hdis _)])
  have hu : D ≤ stabilizer G (g • s) := by
    rw [he]
    exact fun k hk => mem_stabilizer_iff.mpr (smul_orbit (⟨k,hk⟩ : D) _)
  have hi := index_dvd_of_le hu
  rw [index_stabilizer,orbit_smul,← index_stabilizer] at hi
  exact hi

theorem large_cut (hG : ∀ U : Subgroup G, U ≠ ⊤ → 8 ≤ U.index)
    (ha : A.index = 14) (h11 : ¬11 ∣ A.normalCore.index) :
    ∃ v : ℕ, (v = 30 ∨ 36 ≤ v) ∧ v ∣ Nat.card G ∧
      ∀ (D : Subgroup G) (a b : G), Disjoint (a • (A : Set G)) (b • (D : Set G)) →
        ¬7 ∣ D.index → v ∣ D.index := by
  have h7 (U : Subgroup G) (h : U ≠ ⊤) : 7 ≤ U.index := (by decide : 7 ≤ 8).trans (hG U h)
  obtain ⟨B,C,hA,hBC,hC,hmod,hrel,⟨g,hg⟩,hd⟩ := fourteen_cut h7 ha
  refine ⟨B.index,?_,B.index_dvd_card,hd⟩
  have he : 2 ∣ B.index := by
    have hn := not_coprime_of_disjoint hg
    rw [ha] at hn
    have hu : ¬7 ∣ B.index := by unfold Nat.ModEq at hmod;omega
    by_contra hb
    exact hn (((Nat.prime_two.coprime_iff_not_dvd.mpr hb).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hu)).symm)
  have hC8 : C.index ≠ 8 := by
    intro hc
    have hf : ¬HasSevenFactor C := by
      rintro ⟨V,_,hv,_⟩
      have := hG V (by intro h;rw [h,index_top] at hv;omega)
      omega
    rcases disjoint_or_full A C with ⟨a,had⟩ | ht
    · have := full_eight_partner h7 hc hf had
      omega
    have h2 : 2*C.index = B.index := by
      rcases hrel with h|h
      · have hb : B = C := le_antisymm hBC (by
          by_contra ht
          exact (index_strictAnti (lt_of_le_not_ge hBC ht)).ne h.symm)
        rw [hb] at hg
        have := full_eight_partner h7 hc hf hg
        omega
      exact h.symm
    have h5 := not_not.mp (mt (cube_factor h7 hc) hf)
    have hu := section_multiple h7 hBC h2 (.inl ⟨hc,h5⟩) ht hg
    rw [ite_eq_left hc,ha] at hu
    contradiction
  have hn : ¬11 ∣ C.index := fun h => h11 (h.trans (index_dvd_of_le (hA.trans hBC)))
  have := hG C hC
  unfold Nat.ModEq at hmod
  omega

end HerzogSchonheim

