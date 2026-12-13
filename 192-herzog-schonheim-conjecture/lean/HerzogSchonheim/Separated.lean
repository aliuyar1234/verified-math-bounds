module

public import HerzogSchonheim.Embedding
public import HerzogSchonheim.WeightedSolvable

/-! # The unit comparison passes to groups separated by maps into a fixed group -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {Q : Type w} [Group Q] {c : Box} {p : ℕ}

def Separates (Q : Type w) [Group Q] (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ f : G →* Q, f x ≠ 1

variable [Fintype G] [Fintype Q]

theorem trivial_bound (hc : Scheme c (Nat.card G)) (h : Nat.card G = 1) :
    UnitBound.{u,v} c G := by
  intro I
  apply chain_comparison hc
  intro A B _
  have ha := A.index_dvd_card
  rw [h,Nat.dvd_one] at ha
  rw [ha]
  exact one_dvd _

theorem Separates.bound (hs : Separates Q G) (hp : p.Prime) (hq : ¬p ∣ Nat.card Q)
    (hc : Scheme c (Nat.card G)) (hcq : Scheme c (Nat.card Q)) (hu : UnitBound.{w,v} c Q) :
    ¬p ∣ Nat.card G ∧ UnitBound.{u,v} c G := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases h : Nat.card G = 1
    · exact ⟨by rw [← he,h];exact hp.not_dvd_one,trivial_bound hc h⟩
    have hh : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_le_of_ne (Nat.card_pos) (Ne.symm h))
    obtain ⟨x,hx⟩ := exists_ne (1:G)
    obtain ⟨f,hf⟩ := hs x hx
    have hn : f.ker ≠ ⊤ := fun e => hf (MonoidHom.mem_ker.mp (by rw [e];trivial))
    let := Fintype.ofFinite f.ker
    let := Fintype.ofFinite (G ⧸ f.ker)
    have hlt : Nat.card f.ker < Nat.card G := by
      conv_rhs => rw [← f.ker.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hn)
    have sep : Separates Q f.ker := by
      intro y hy
      obtain ⟨g,hg⟩ := hs y.val (fun e => hy (Subtype.ext e))
      exact ⟨g.comp f.ker.subtype,hg⟩
    obtain ⟨h0,h1⟩ := ih _ (hlt.trans_eq he) (G := f.ker) sep
      (hc.of_dvd f.ker.card_subgroup_dvd_card) rfl
    have h2 : UnitBound.{u,v} c (G ⧸ f.ker) := hu.of_injective hcq (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
    refine ⟨?_,UnitBound.extend hc h1 h2⟩
    rw [← he,← f.ker.card_mul_index,index_ker]
    exact hp.not_dvd_mul h0 (fun h => hq (h.trans f.range.card_subgroup_dvd_card))

omit [Fintype G] [Fintype Q] in
theorem separates_core {N : Subgroup G} [N.Normal] (f : N →* Q) :
    Separates Q (N.map (QuotientGroup.mk' (f.ker.map N.subtype).normalCore)) := by
  let L := f.ker.map N.subtype
  let T := L.normalCore
  let π := QuotientGroup.mk' T
  let a := π.subgroupMap N
  have ha : Function.Surjective a := π.subgroupMap_surjective N
  intro x hx
  obtain ⟨y,rfl⟩ := ha x
  have hy : y.val ∉ T := by
    intro hy
    exact hx (Subtype.ext (QuotientGroup.eq_one_iff _ |>.mpr hy))
  change ¬∀ g : G, g * y.val * g⁻¹ ∈ L at hy
  push Not at hy
  obtain ⟨g,hg⟩ := hy
  let b := f.comp (MulAut.conjNormal (H := N) g).toMonoidHom
  have hker : a.ker ≤ b.ker := by
    intro z hz
    have hz' : z.val ∈ T := (QuotientGroup.eq_one_iff _).mp
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hz))
    obtain ⟨w,hw,he⟩ := hz' g
    have he' : w = MulAut.conjNormal g z := Subtype.ext he
    exact (show MulAut.conjNormal g z ∈ f.ker from he' ▸ hw)
  refine ⟨a.liftOfSurjective ha ⟨b,hker⟩,?_⟩
  intro he
  simp only [MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply] at he
  exact hg ⟨MulAut.conjNormal g y,MonoidHom.mem_ker.mpr he,rfl⟩

end HerzogSchonheim.Exponents
