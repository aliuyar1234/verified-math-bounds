module

public import HerzogSchonheim.Scored

/-! # The discounted comparison on subdirect products of a simple group -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {Q : Type w} [Group Q] {c : Box} {p : ℕ}

def OntoSeparates (Q : Type w) [Group Q] (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ f : G →* Q, Function.Surjective f ∧ f x ≠ 1

theorem onto_core {N : Subgroup G} [N.Normal] {f : N →* Q} (hf : Function.Surjective f) :
    OntoSeparates Q (N.map (QuotientGroup.mk' (f.ker.map N.subtype).normalCore)) := by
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
  refine ⟨a.liftOfSurjective ha ⟨b,hker⟩,?_,?_⟩
  · intro t
    obtain ⟨z,rfl⟩ := hf t
    refine ⟨a ((MulAut.conjNormal g).symm z),?_⟩
    simp only [MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply,b,
      MonoidHom.comp_apply]
    exact congrArg f ((MulAut.conjNormal g).apply_symm_apply z)
  intro he
  simp only [MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply] at he
  exact hg ⟨MulAut.conjNormal g y,MonoidHom.mem_ker.mpr he,rfl⟩

theorem OntoSeparates.restrict [IsSimpleGroup Q] (hs : OntoSeparates Q G)
    (N : Subgroup G) [N.Normal] : OntoSeparates Q N := by
  intro x hx
  obtain ⟨f,hf,he⟩ := hs x.val (fun h => hx (Subtype.ext h))
  have : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map f)).resolve_left (by
    intro h
    exact he (show f x.val ∈ (⊥ : Subgroup Q) by rw [← h];exact ⟨_,x.property,rfl⟩))
  refine ⟨f.comp N.subtype,?_,he⟩
  intro y
  obtain ⟨z,hz,hzy⟩ := (show y ∈ N.map f by rw [ht];trivial)
  exact ⟨⟨z,hz⟩,hzy⟩

variable [Fintype G] [Fintype Q] [IsSimpleGroup Q]

theorem OntoSeparates.bound (hs : OntoSeparates Q G) (hp : p.Prime) (hq : ¬p ∣ Nat.card Q)
    (hc : Scheme c (Nat.card G)) (hu : Scored.{w,v} c (⊤ : Subgroup Q)) :
    ¬p ∣ Nat.card G ∧ Scored.{u,v} c (⊤ : Subgroup G) := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases h : Nat.card G = 1
    · exact ⟨by rw [← he,h];exact hp.not_dvd_one,UnitBound.scored (trivial_bound hc h) _⟩
    have hh : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_le_of_ne (Nat.card_pos) (Ne.symm h))
    obtain ⟨x,hx⟩ := exists_ne (1:G)
    obtain ⟨f,hf,hx'⟩ := hs x hx
    have hn : f.ker ≠ ⊤ := fun e => hx' (MonoidHom.mem_ker.mp (by rw [e];trivial))
    let := Fintype.ofFinite f.ker
    let := Fintype.ofFinite (G ⧸ f.ker)
    have hlt : Nat.card f.ker < Nat.card G := by
      conv_rhs => rw [← f.ker.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top hn)
    obtain ⟨h0,h1⟩ := ih _ (hlt.trans_eq he) (G := f.ker) (hs.restrict f.ker)
      (hc.of_dvd f.ker.card_subgroup_dvd_card) rfl
    have h2 : Scored.{u,v} c ((⊤ : Subgroup G).map (QuotientGroup.mk' f.ker)) := by
      let e := QuotientGroup.quotientKerEquivOfSurjective f hf
      apply Scored.of_equiv e
      rw [Subgroup.map_top,MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _),
        Subgroup.map_top,MonoidHom.range_eq_top_of_surjective e.toMonoidHom e.surjective]
      exact hu
    refine ⟨?_,Scored.extend hc le_top h1 h2⟩
    rw [← he,← f.ker.card_mul_index,index_ker,f.range_eq_top_of_surjective hf,card_top]
    exact hp.not_dvd_mul h0 hq

end HerzogSchonheim.Exponents

