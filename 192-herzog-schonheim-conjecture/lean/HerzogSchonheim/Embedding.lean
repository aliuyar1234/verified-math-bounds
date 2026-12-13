module

public import HerzogSchonheim.DensityShift
public import HerzogSchonheim.Volumes
public import HerzogSchonheim.WeightedQuotient

/-! # Restriction and extension of the unit comparison -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v w
variable {G : Type u} [Group G] [Fintype G] {Q : Type w} [Group Q] [Fintype Q] {c : Box}

def UnitBound (c : Box) (G : Type u) [Group G] [Fintype G] : Prop :=
  Comparison.{u,v} c (fun _ : Subgroup G => 1)

theorem UnitBound.of_injective (hq : UnitBound.{w,v} c Q) (hc : Scheme c (Nat.card Q))
    (f : G →* Q) (hf : Function.Injective f) : UnitBound.{u,v} c G := by
  intro I T H g
  let V := fun i => (H i).map f
  let a := fun i => f (g i)
  have he (i : I) : (V i).index = (H i).index * f.range.index :=
    (H i).index_map_of_injective hf
  have hh : Valid c V a T := by
    have hu := hq T V a
    rwa [reward_unit] at hu
  rw [reward_unit]
  change Valid c H g T
  rw [valid_iff] at hh ⊢
  have hsub : covered V a T ⊆ f '' covered H g T := by
    rintro y ⟨i,hi,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨g i * x,⟨i,hi,x,hx,rfl⟩,map_mul f _ _⟩
  have hidx : Nat.card f.range = Nat.card G := by
    rw [← Subgroup.index_ker,f.ker_eq_bot hf,Subgroup.index_bot]
  have hvol : vol c V T = vol c H T := by
    have hfd := hc.2 _ f.range.index_dvd_card
    unfold vol
    simp_rw [he]
    rw [density_shift c T (fun i => (H i).index)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (fun i _ => ⟨Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,
        (hc.2 _ (by rw [← he];exact (V i).index_dvd_card)).1⟩) hfd.1,
      hfd.2,← mul_assoc,inv_index_eq,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),hidx]
  rw [hvol] at hh
  exact hh.trans (Nat.cast_le.mpr ((Set.ncard_le_ncard hsub).trans
    (Set.ncard_image_of_injective _ hf).le))

theorem UnitBound.extend {N : Subgroup G} [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    (hc : Scheme c (Nat.card G)) (hN : UnitBound.{u,v} c N)
    (hQ : UnitBound.{u,v} c (G ⧸ N)) : UnitBound.{u,v} c G := by
  have hh : Comparison.{u,v} c (fun _ : Subgroup G => 1*1) :=
    Comparison.series_step (fun _ => zero_le_one) (fun _ => zero_le_one) hc hN hQ
  simp only [one_mul] at hh
  exact @hh

end HerzogSchonheim.Exponents
