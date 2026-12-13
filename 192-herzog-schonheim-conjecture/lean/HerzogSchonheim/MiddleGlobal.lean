module

public import HerzogSchonheim.MiddleAt
import all HerzogSchonheim.FiberBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The averaged packing inequality -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {K J H : Subgroup G} {n p : ℕ}
    {ι : Type v} [Fintype ι] {U : ι → Subgroup G} {g : ι → G}

set_option maxHeartbeats 1000000 in
theorem packing_estimate : PackingEstimate.{u,v} := by
  intro V _ _ K J H n p h hl hk hj hh I _ U g P hi
  have : K.Normal := hk.1.1.choose
  have : J.Normal := hj.2.1.choose
  let D := whole K H U
  let M := marks K H U
  let T := active H U
  have hd (i : I) (hi : i ∈ D) : ¬p ∣ (U i).index := fun he =>
    hh.1.2.choose_spec.1 (he.trans (index_dvd_of_le (mem_filter.mp hi).2))
  have hm (i : I) (hi : i ∈ M) : ¬p ∣ (U i).index := hd i (mem_filter.mp hi).1
  have hD := four_mass h hl hk hi.injOn hd g
  have hM := four_mass h hl hk hi.injOn hm g
  have hu := sum_le_sum (s := univ) (fun x _ => packing_at h hl hk hj hh P x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    general_mass,general_mass,general_mass] at hu
  have hf : 0 ≤ mass U T := sum_nonneg fun _ _ => by positivity
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℚ) (Nat.card V)) hf
  have hn : (0:ℚ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
  rw [PackingPrice,loadAt,← mul_div_assoc,div_le_iff₀ hn]
  unfold T at ht
  unfold D at hD
  unfold M at hM
  linarith only [hu,hD,hM,ht]

end HerzogSchonheim.Exponents.Middle

namespace HerzogSchonheim.Exponents
universe u v

theorem remaining_of_incidence (hi : IncidencePrice) : RemainingCases.{u,v} :=
  remaining_of_two hi Middle.packing_estimate

end HerzogSchonheim.Exponents
