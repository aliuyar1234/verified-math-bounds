module

public import HerzogSchonheim.DoubleOrbit
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # A common divisor for every disjoint partner of index prime to p -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

omit [Finite G] [Finite X] in
private theorem stab_split {s : Set X} {g : G} (h : g • s = s ∨ g • s = sᶜ) :
    g ∈ stabilizer G ({s,sᶜ} : Set (Set X)) := by
  apply mem_stabilizer_iff.mpr
  rw [Set.smul_set_insert,Set.smul_set_singleton,Set.smul_set_compl]
  rcases h with h | h
  · rw [h]
  rw [h,compl_compl,Set.pair_comm]

private theorem nor_split [IsPretransitive G X] [Fact p.Prime] (hp : 2 < p)
    (hc : Nat.card X = 2*p) (P : Sylow p G) (x : X) :
    normalizer (P : Set G) ≤ stabilizer G ({orbit P x,(orbit P x)ᶜ} : Set (Set X)) := by
  intro g hg
  apply stab_split
  have he : g • orbit P x = orbit P (g • x) := Set.eq_of_subset_of_ncard_le
    (conj_orbit_le P g x (by rw [Sylow.smul_eq_iff_mem_normalizer.mpr hg]))
    (by rw [Set.ncard_smul_set,sylow_double hp hc,sylow_double hp hc])
  rw [he]
  by_cases hx : g • x ∈ orbit P x
  · exact .inl (orbit_eq_iff.mpr hx)
  right
  refine Set.eq_of_subset_of_ncard_le ?_ (by
    rw [Set.ncard_compl,sylow_double hp hc,
      sylow_double hp hc,hc]
    omega)
  exact fun _ hy hz => hx (mem_orbit_trans (mem_orbit_symm.mp hy) hz)

omit [Finite G] in
private theorem split_proper [IsPretransitive G X] (hG : ∀ U : Subgroup G, U ≠ ⊤ → 2 < U.index)
    (s : Set X) (hl : 0 < s.ncard) (hu : s.ncard < Nat.card X) :
    stabilizer G ({s,sᶜ} : Set (Set X)) ≠ ⊤ := by
  intro he
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hl
  have hn : stabilizer G s ≠ ⊤ := by
    intro ht
    have hs : s = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨g,rfl⟩ := exists_smul_eq G x y
      have hh := mem_stabilizer_iff.mp (show g ∈ stabilizer G s by rw [ht];trivial)
      exact hh ▸ Set.smul_mem_smul_set hx
    rw [hs,Set.ncard_univ] at hu
    exact (lt_irrefl _ hu)
  have ho : orbit G s ⊆ ({s,sᶜ} : Set (Set X)) := by
    rintro _ ⟨g,rfl⟩
    have hh := mem_stabilizer_iff.mp (show g ∈ stabilizer G ({s,sᶜ} : Set (Set X)) by rw [he];trivial)
    exact hh ▸ Set.smul_mem_smul_set (Set.mem_insert _ _)
  have hs : s ≠ sᶜ := fun e => (show x ∈ sᶜ from e ▸ hx) hx
  have hh := hG _ hn
  rw [index_stabilizer] at hh
  exact hh.not_ge ((Set.ncard_le_ncard ho).trans_eq (Set.ncard_pair hs))

theorem double_partner {A : Subgroup G} (hp : p.Prime) (hp2 : 2 < p)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 2 < U.index) (ha : A.index = 2*p) :
    ∃ C : Subgroup G, C ≠ ⊤ ∧ A.normalCore ≤ C ∧ C.index ≡ 1 [MOD p] ∧
      ∀ (B : Subgroup G) (a b : G), Disjoint (a • (A : Set G)) (b • (B : Set G)) →
        ¬p ∣ B.index → C.index ∣ B.index := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  let x : G ⧸ A := QuotientGroup.mk (1:G)
  let s := orbit P x
  have hc : Nat.card (G ⧸ A) = 2*p := ha
  have hs : s.ncard = p := sylow_double hp2 hc P x
  let C := stabilizer G ({s,sᶜ} : Set (Set (G ⧸ A)))
  have ht : stabilizer G s ≤ C := fun _ h => stab_split (.inl (mem_stabilizer_iff.mp h))
  refine ⟨C,split_proper hG s (by omega) (by omega),?_,over_normalizer P
    (nor_split hp2 hc P x),?_⟩
  · refine le_trans ?_ ht
    rw [A.normalCore_eq_ker]
    intro g hg
    have hfix (y : G ⧸ A) : g • y = y :=
      Equiv.congr_fun (MonoidHom.mem_ker.mp hg) y
    apply mem_stabilizer_iff.mpr
    change (fun y => g • y) '' s = s
    simp [hfix]
  intro B a b hdis hb
  obtain ⟨Q,hQ⟩ := sylow_of_index hb
  obtain ⟨g,rfl⟩ := exists_smul_eq G P Q
  have he : g • s = orbit B (g • x) := Set.eq_of_subset_of_ncard_le
    (conj_orbit_le P g x hQ) (by rw [Set.ncard_smul_set,hs,
      double_orbit hp hc hb _ (intransitive_of_disjoint hdis _)])
  have hu : B ≤ stabilizer G (g • s) := by
    rw [he]
    exact fun k hk => mem_stabilizer_iff.mpr (smul_orbit (⟨k,hk⟩ : B) _)
  have hd := index_dvd_of_le hu
  rw [index_stabilizer,orbit_smul,← index_stabilizer] at hd
  exact (index_dvd_of_le ht).trans hd

end HerzogSchonheim
