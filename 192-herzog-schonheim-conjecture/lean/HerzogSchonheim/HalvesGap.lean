module

public import HerzogSchonheim.HalfBlocks
public import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # A large intersection gives a subgroup of index two -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G X : Type*} [Group G] [Finite X] [MulAction G X]

theorem no_gap (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {s : Set X} (hl : 7 ≤ s.ncard) (hu : s.ncard ≤ 9)
    {a : G} (ha : a • s = sᶜ)
    (gap : ∀ g : G, 7 ≤ (s ∩ g • s).ncard ∨ 7 ≤ (s ∩ (g • s)ᶜ).ncard) : False := by
  let U : Subgroup G := {
    carrier := {g | 7 ≤ (s ∩ g • s).ncard}
    one_mem' := by simpa using hl
    inv_mem' := by
      intro g h
      change 7 ≤ (s ∩ g⁻¹ • s).ncard
      rw [← Set.ncard_smul_set g, Set.smul_set_inter,smul_inv_smul,Set.inter_comm]
      exact h
    mul_mem' := by
      intro g k hg hk
      change 7 ≤ (s ∩ g • s).ncard at hg
      change 7 ≤ (s ∩ k • s).ncard at hk
      rw [← Set.ncard_smul_set g,Set.smul_set_inter,← mul_smul] at hk
      change 7 ≤ (s ∩ (g*k) • s).ncard
      apply (gap _).resolve_right
      intro h
      have h1 := Set.ncard_union_add_ncard_inter (s ∩ g • s) (g • s ∩ (g*k) • s)
      have h2 := Set.ncard_le_ncard (show (s ∩ g • s) ∪ (g • s ∩ (g*k) • s) ⊆ g • s from
        Set.union_subset Set.inter_subset_right Set.inter_subset_left)
      have h3 := Set.ncard_le_ncard (show (s ∩ g • s) ∩ (g • s ∩ (g*k) • s) ⊆ s ∩ (g*k) • s from
        fun _ h => ⟨h.1.1,h.2.2⟩)
      rw [Set.ncard_smul_set] at h2
      have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard s ((g*k) • s)
      rw [Set.sdiff_eq] at h4
      omega }
  have hn : a ∉ U := by
    change ¬7 ≤ (s ∩ a • s).ncard
    simp [ha]
  have he : U.index = 2 := index_eq_two_iff_exists_notMem_and.mpr ⟨a,hn,by
    intro b
    change 7 ≤ (s ∩ (b*a) • s).ncard ∨ 7 ≤ (s ∩ b • s).ncard
    rw [mul_smul,ha,Set.smul_set_compl]
    exact (gap b).symm⟩
  have := hG U (by intro h;rw [h,index_top] at he;omega)
  omega

omit [Finite X] in
theorem transitive_halves {B C : Subgroup G} (_hle : B ≤ C) (h2 : B.relIndex C = 2)
    (x : X) (ht : orbit C x = Set.univ) (hn : orbit B x ≠ Set.univ) :
    ∃ a : G, a • orbit B x = (orbit B x)ᶜ := by
  obtain ⟨u,hu,hu',hrow⟩ := relIndex_eq_two_iff_exists_notMem_and.mp h2
  obtain ⟨a,ha,ha',hcol⟩ := relIndex_eq_two_iff_exists_notMem_and'.mp h2
  let s := orbit B x
  have hh (c : G) (hc : c ∈ C) : c ∈ B ∨ c * a⁻¹ ∈ B := by
    rcases hrow c hc with h | h
    · have h' := (hrow a ha).resolve_right ha'
      exact .inr (by simpa [mul_assoc] using B.mul_mem h (B.inv_mem h'))
    exact .inl h
  refine ⟨a⁻¹,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩ hy
    apply hn
    apply Set.eq_univ_of_forall
    intro w
    have ht' : orbit C (a⁻¹ • z) = Set.univ :=
      (orbit_eq_iff.mpr (show a⁻¹ • z ∈ orbit C x by rw [ht];trivial)).trans ht
    obtain ⟨c,rfl⟩ := (show w ∈ orbit C (a⁻¹ • z) by rw [ht'];trivial)
    rcases hh c.val c.property with h | h
    · exact mem_orbit_trans (show c.val • (a⁻¹ • z) ∈ orbit B (a⁻¹ • z) from ⟨⟨_,h⟩,rfl⟩) hy
    change c.val • (a⁻¹ • z) ∈ orbit B x
    rw [← mul_smul]
    exact mem_orbit_trans (show (c.val*a⁻¹) • z ∈ orbit B z from ⟨⟨_,h⟩,rfl⟩) hz
  intro hy
  obtain ⟨c,rfl⟩ := (show y ∈ orbit C x by rw [ht];trivial)
  have hc := (hcol c.val c.property).resolve_right (fun h => hy ⟨⟨_,h⟩,rfl⟩)
  exact ⟨(a*c.val) • x,⟨⟨_,hc⟩,rfl⟩,by change a⁻¹ • ((a*c.val) • x) = c.val • x;rw [mul_smul,inv_smul_smul]⟩

end HerzogSchonheim
