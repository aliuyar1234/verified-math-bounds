module

public import HerzogSchonheim.Subdirect
import all HerzogSchonheim.TwinResidual

/-! # Constructing the innermost residual and keeping track of the exceptional steps -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup Finset
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [Finite G] {Q : Type w} [Group Q] [Fintype Q]
    {K J H T : Subgroup G} {n p : ℕ}

def Rated (n p : ℕ) (J H : Subgroup G) : Prop :=
  H ≤ J ∧ ∃ _ : H.Normal, ¬p ∣ H.index ∧
    ∀ [Fintype (G ⧸ H)], Scored.{u,v} (psi n) (J.map (QuotientGroup.mk' H))

def MaxRated (n p : ℕ) (J H : Subgroup G) : Prop :=
  Rated.{u,v} n p J H ∧ ∀ T : Subgroup G, Rated.{u,v} n p J T → T.index ≤ H.index

theorem MaxPsi.last (hj : MaxPsi.{u,v} n p K J) :
    ∃ H : Subgroup G, MaxRated.{u,v} n p J H := by
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  have he : Rated.{u,v} n p J J := by
    obtain ⟨hJ,hp,hb⟩ := hj.2.1
    refine ⟨le_rfl,hJ,hp,?_⟩
    intro ft
    exact UnitBound.scored hb _
  let S := (univ : Finset (Subgroup G)).filter (Rated.{u,v} n p J)
  obtain ⟨H,hH,hh⟩ := exists_max_image S Subgroup.index ⟨J,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨H,(mem_filter.mp hH).2,fun T ht => hh T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

private theorem rated_step [J.Normal] [H.Normal] [T.Normal]
    (h : Pad G n p) (hH : Rated.{u,v} n p J H) (ht : T ≤ H)
    (hs : ¬p ∣ Nat.card (H.map (QuotientGroup.mk' T)) ∧
      ∀ [Fintype (H.map (QuotientGroup.mk' T))],
        Scored.{u,v} (psi n) (⊤ : Subgroup (H.map (QuotientGroup.mk' T)))) :
    Rated.{u,v} n p J T := by
  let π := QuotientGroup.mk' T
  let R := H.map π
  let e := QuotientGroup.quotientQuotientEquivQuotient T H ht
  have hh : Nat.card R * H.index = T.index :=
    (show R.index = H.index from Nat.card_congr e.toEquiv) ▸ R.card_mul_index
  obtain ⟨hHJ,_,hp,hq⟩ := hH
  refine ⟨ht.trans hHJ,inferInstance,hh ▸ h.prime.not_dvd_mul hs.1 hp,?_⟩
  intro ft
  let := Fintype.ofFinite R
  let := Fintype.ofFinite (G ⧸ H)
  let := Fintype.ofFinite ((G ⧸ T) ⧸ R)
  have hps : Scheme (psi n) (Nat.card (G ⧸ T)) :=
    h.ps.of_dvd (T.index_dvd_card.trans h.hd)
  apply Scored.extend hps (show R ≤ J.map π from map_mono hHJ) hs.2
  apply Scored.of_equiv e
  rw [Subgroup.map_map,Subgroup.map_map]
  have hel : (e.toMonoidHom.comp (QuotientGroup.mk' R)).comp π = QuotientGroup.mk' H := by
    ext x
    rfl
  change Scored (psi n) (J.map ((e.toMonoidHom.comp (QuotientGroup.mk' R)).comp π))
  rw [hel]
  exact hq

theorem MaxRated.trivial [J.Normal] (h : Pad G n p) (hh : MaxRated.{u,v} n p J H)
    (hq : ¬p ∣ Nat.card Q) (hd : Nat.card Q ∣ n)
    (hs : UnitBound.{w,v} (psi n) Q) (f : H →* Q) (x : H) : f x = 1 := by
  have : H.Normal := hh.1.2.choose
  let T := (f.ker.map H.subtype).normalCore
  let R := H.map (QuotientGroup.mk' T)
  have ht : T ≤ H := (normalCore_le _).trans (map_subtype_le _)
  have hb : ∀ [Fintype R], ¬p ∣ Nat.card R ∧ UnitBound.{u,v} (psi n) R := by
    intro ft
    have hc : Scheme (psi n) (Nat.card R) := h.ps.of_dvd
      (R.card_subgroup_dvd_card.trans (T.index_dvd_card.trans h.hd))
    exact (separates_core f).bound h.prime hq hc (h.ps.of_dvd hd) hs
  let := Fintype.ofFinite R
  refine trivial_of_index f (hh.2 T (rated_step h hh.1 ht ⟨hb.1,?_⟩)) x
  intro ft
  exact UnitBound.scored hb.2 _

theorem MaxRated.no_simple [J.Normal] [IsSimpleGroup Q] (h : Pad G n p)
    (hh : MaxRated.{u,v} n p J H) (hq : ¬p ∣ Nat.card Q)
    (hs : Scored.{w,v} (psi n) (⊤ : Subgroup Q))
    (f : H →* Q) (hf : Function.Surjective f) : False := by
  have : H.Normal := hh.1.2.choose
  let T := (f.ker.map H.subtype).normalCore
  let R := H.map (QuotientGroup.mk' T)
  have ht : T ≤ H := (normalCore_le _).trans (map_subtype_le _)
  have hb : ∀ [Fintype R], ¬p ∣ Nat.card R ∧ Scored.{u,v} (psi n) (⊤ : Subgroup R) := by
    intro ft
    have hc : Scheme (psi n) (Nat.card R) := h.ps.of_dvd
      (R.card_subgroup_dvd_card.trans (T.index_dvd_card.trans h.hd))
    exact (onto_core hf).bound h.prime hq hc hs
  let := Fintype.ofFinite R
  obtain ⟨y,hy⟩ := exists_ne (1:Q)
  obtain ⟨x,rfl⟩ := hf y
  refine hy (trivial_of_index f (hh.2 T (rated_step h hh.1 ht ⟨hb.1,?_⟩)) x)
  intro ft
  exact hb.2

end HerzogSchonheim.Exponents

