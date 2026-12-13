module

public import HerzogSchonheim.LevelFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summing the level estimates and bounding the cost of every exceptional step -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {K J H : Subgroup G} {n p : ℕ}
    {ι : Type v} [Fintype ι] {U : ι → Subgroup G} {g : ι → G}

def PackingPrice (K H : Subgroup G) (U : ι → Subgroup G) (g : ι → G) : Prop :=
  9/100 * loadAt K H U g ≤ 3/4 * (1 + 9/10) * mass U (active H U)

variable [K.Normal] [J.Normal] [H.Normal]

set_option maxHeartbeats 900000 in
omit [K.Normal] [J.Normal] in
theorem level_mass (h : Pad G n p) (hl : Last n p)
    (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J) (hh : H ≤ J)
    (hm : ∀ A : Subgroup H, A ≠ ⊤ → 8 ≤ A.index)
    (P : IsPartition U g) (hi : Function.Injective fun i => (U i).index) {j : ι → ℕ}
    (hd : ∀ i, 504 ^ j i * sectionIndex (U i) J K ∣ sectionIndex (U i) H K)
    (s : ℕ) :
    3/4 * mass U ((active H U).filter fun i => s < j i) ≤
      21/10 * (1/504:ℚ)^(s+1) * loadAt K H U g := by
  let T := (active H U).filter fun i => s < j i
  have hn : (0:ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hr := hl.rate_pos
  rcases T.eq_empty_or_nonempty with h0 | hs
  · have hh : 0 ≤ loadAt K H U g := by
      refine div_nonneg (sum_nonneg fun x _ => ?_) hn.le
      unfold factorAt
      split
      · exact (saving_pos _).le
      exact le_rfl
    change 3/4 * mass U T ≤ _
    rw [h0,mass,sum_empty,mul_zero]
    positivity
  have : K.Normal := hk.1.1.choose
  let := Fintype.ofFinite (G ⧸ K)
  obtain ⟨hc,he⟩ := theta_scheme h.pos ((by decide : 10 ∣ 5040).trans h.full)
  have ht := unit_mass (N := K) (c := theta n) (p := 3/4 * rate n)
    (H := U) ⟨hc.of_dvd h.hd,he⟩ hs hi.injOn hk.1.1.choose_spec.2 g
  have hv := sum_le_sum (s := univ) (fun x _ => level_at h hl hk hj hh hm P hd s x)
  rw [← mul_sum,← mul_sum] at hv
  have ha := ht.le.trans hv
  rw [loadAt,← mul_div_assoc,le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ hr
  unfold T at ha
  linarith only [ha]

set_option maxHeartbeats 900000 in
omit [K.Normal] in
theorem last_finish (h : Pad G n p) (hl : Last n p)
    (hk : MaxBoth.{u,v} n p K) (hj : MaxPsi.{u,v} n p K J) (hh : Rated.{u,v} n p J H)
    (hm : ∀ A : Subgroup H, A ≠ ⊤ → 8 ≤ A.index)
    (P : IsPartition U g) (hi : Function.Injective fun i => (U i).index)
    (hs : (active K U).Nonempty) (hx : PackingPrice K H U g)
    (hy : LastPrice.{u,v} H n) : False := by
  have : K.Normal := hk.1.1.choose
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨j,hc,hd⟩ := hh.additional hj.1
  let e (i : ι) := j ((U i ⊔ H).map (QuotientGroup.mk' H))
  have hm' := last_mass h hy P hi j hc
  have ho : 0 < loadAt K H U g := load_pos hs
  refine discount_contradiction (active H U) e (fun i => ((U i).index : ℚ)⁻¹)
    ho.le (le_rfl : (0:ℚ) ≤ 0) (by rwa [add_zero]) ?_ ?_ ?_
  · simpa only [mul_zero,add_zero,PackingPrice,mass] using hx
  · simp only [div_eq_mul_inv] at hm'
    change 5/8 * (∑ i ∈ active H U, (2/3:ℚ)^e i * ((U i).index:ℚ)⁻¹) ≤
      121/200 * mass U (active H U)
    unfold e
    linarith only [hm']
  intro s
  rw [mul_zero,add_zero]
  exact level_mass h hl hk hj hh.1 hm P hi (j := e) (fun i => hd (U i)) s

end HerzogSchonheim.Exponents

