module

public import HerzogSchonheim.Separated

/-! # A maximal quotient controlled by comparisons on a fixed group -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [Finite G] {Q : Type w} [Group Q] [Fintype Q]
    {c : Box} {p : ℕ}

def Good (c : Box) (p : ℕ) (N : Subgroup G) : Prop :=
  ∃ _ : N.Normal, ¬p ∣ N.index ∧ ∀ [Fintype (G ⧸ N)], UnitBound.{u,v} c (G ⧸ N)

private theorem Good.reduce {N : Subgroup G} [hN : N.Normal]
    (hp : p.Prime) (hq : ¬p ∣ Nat.card Q) (hc : Scheme c (Nat.card G))
    (hcq : Scheme c (Nat.card Q)) (hu : UnitBound.{w,v} c Q)
    (h : Good.{u,v} c p N) (f : N →* Q) : Good.{u,v} c p (f.ker.map N.subtype).normalCore := by
  let T := (f.ker.map N.subtype).normalCore
  have ht : T ≤ N := (normalCore_le _).trans (map_subtype_le _)
  let π := QuotientGroup.mk' T
  let R := N.map π
  let ft0 := Fintype.ofFinite (G ⧸ T)
  let := Fintype.ofFinite R
  let := Fintype.ofFinite (G ⧸ N)
  have hc' : Scheme c (Nat.card (G ⧸ T)) := hc.of_dvd T.index_dvd_card
  have hs : Separates Q R := separates_core f
  obtain ⟨hl,hl'⟩ := hs.bound hp hq (hc'.of_dvd R.card_subgroup_dvd_card) hcq hu
  obtain ⟨_,hn,hb⟩ := h
  have he := QuotientGroup.quotientQuotientEquivQuotient T N ht
  have heq : R.index = N.index := Nat.card_congr he.toEquiv
  refine ⟨inferInstance,?_,?_⟩
  · have hh : Nat.card R * N.index = T.index := heq ▸ R.card_mul_index
    change ¬p ∣ T.index
    rw [← hh]
    exact hp.not_dvd_mul hl hn
  intro ft
  change Fintype (G ⧸ T) at ft
  have hft : ft = ft0 := Subsingleton.elim _ _
  subst ft
  let := Fintype.ofFinite ((G ⧸ T) ⧸ R)
  have hq' : UnitBound.{u,v} c ((G ⧸ T) ⧸ R) :=
    UnitBound.of_injective hb (hc.of_dvd N.index_dvd_card) he.toMonoidHom he.injective
  intro I
  exact UnitBound.extend hc' hl' hq'

theorem controlled_quotient (hp : p.Prime) (hq : ¬p ∣ Nat.card Q) (hc : Scheme c (Nat.card G))
    (hcq : Scheme c (Nat.card Q)) (hu : UnitBound.{w,v} c Q) :
    ∃ N : Subgroup G, Good.{u,v} c p N ∧ ∀ f : N →* Q, ∀ x : N, f x = 1 := by
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  let S := (univ : Finset (Subgroup G)).filter (Good.{u,v} c p)
  have htop : Good.{u,v} c p (⊤ : Subgroup G) := by
    refine ⟨inferInstance,by rw [index_top];exact hp.not_dvd_one,?_⟩
    intro ft
    exact trivial_bound (hc.of_dvd (index_dvd_card _)) index_top
  obtain ⟨N,hN,hmax⟩ := exists_max_image S Subgroup.index ⟨⊤,mem_filter.mpr ⟨mem_univ _,htop⟩⟩
  have hn := (mem_filter.mp hN).2
  refine ⟨N,hn,?_⟩
  obtain ⟨hNorm,_,_⟩ := hn
  have hg := (mem_filter.mp hN).2
  intro f x
  have hT := Good.reduce hp hq hc hcq hu hg f
  let T := (f.ker.map N.subtype).normalCore
  have ht : T ≤ N := (normalCore_le _).trans (map_subtype_le _)
  have he : N ≤ T := by
    by_contra hb
    exact (hmax T (mem_filter.mpr ⟨mem_univ _,hT⟩)).not_gt (index_strictAnti (lt_of_le_not_ge ht hb))
  obtain ⟨y,hy,hy'⟩ := (f.ker.map N.subtype).normalCore_le (he x.property)
  exact MonoidHom.mem_ker.mp (show x ∈ f.ker from (show y = x from Subtype.ext hy') ▸ hy)

end HerzogSchonheim.Exponents
