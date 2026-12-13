module

public import HerzogSchonheim.LevelMass
public import HerzogSchonheim.TwentyNine

/-! # Reduction of the five remaining prime supports to incidence, packing and local density -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical
universe u v

def IncidencePrice := ∀ z ∈ Alt7.incidence, Alt7.Enough z.1 z.2

def PackingEstimate : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {K J H : Subgroup G} {n p : ℕ},
    Pad G n p → Last n p → MaxBoth.{u,v} n p K → MaxPsi.{u,v} n p K J →
    MaxRated.{u,v} n p J H → ∀ {ι : Type v} [Fintype ι] (U : ι → Subgroup G) (g : ι → G),
      IsPartition U g → Function.Injective (fun i => (U i).index) → PackingPrice K H U g

def InnerEstimate : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {J H : Subgroup G} [J.Normal] {n p : ℕ},
    Pad G n p → Last n p → MaxRated.{u,v} n p J H →
    (∀ A : Subgroup H, A ≠ ⊤ → 8 ≤ A.index) → LastPrice.{u,v} H n

theorem remaining_from_three (hI : IncidencePrice) (hP : PackingEstimate.{u,v})
    (hL : InnerEstimate.{u,v}) : RemainingCases.{u,v} := by
  apply remaining_iff_below29.mpr
  intro G _ _ ι _ hc U g P _ _ hcrit p hp h11 h29 hs
  refine repeated_iff.mpr fun hi => ?_
  let := Fintype.ofFinite G
  let n := (210 * Nat.card G) ^ 8
  have hd : Nat.card G ∣ n := (dvd_mul_left _ 210).trans (dvd_pow_self _ (by decide : 8 ≠ 0))
  have hpad : 210^8 ∣ n := pow_dvd_pow_of_dvd (dvd_mul_right _ _) 8
  have he : n.primeFactors = {2,3,5,7,p} := by
    rw [show n = _ from rfl,Nat.primeFactors_pow _ (by decide : 8 ≠ 0),
      Nat.primeFactors_mul (by decide) Nat.card_pos.ne',hs]
    have h : (210:ℕ).primeFactors = {2,3,5,7} := by decide +kernel
    rw [h]
    ext i
    simp
  have hn : 0 < n := pow_pos (Nat.mul_pos (by decide) Nat.card_pos) _
  have h : Pad G n p := ⟨hn,hd,(by decide : 5040 ∣ 210^8).trans hpad,hp,by omega⟩
  have hl : Last n p := ⟨hn,hpad,hp,by omega,h29,he⟩
  obtain ⟨K,J,H,hk,hj,hh,_⟩ := h.chain.{u,v}
  have : K.Normal := hk.1.1.choose
  have : J.Normal := hj.2.1.choose
  have : H.Normal := hh.1.2.choose
  have hm := hh.min_eight h hI
  have hu := active_nonempty (H := K) (p := p) (by rw [hs];simp)
    hcrit.1.2.1 hk.1.1.choose_spec.1 hc P hi
  exact last_finish h hl hk hj hh.1 hm P hi hu (hP h hl hk hj hh U g P hi) (hL h hl hh hm)

end HerzogSchonheim.Exponents

