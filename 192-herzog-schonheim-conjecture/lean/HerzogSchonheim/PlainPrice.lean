module

public import HerzogSchonheim.PairCharge
public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Eight-point actions without a seven-point factor -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise

private abbrev S := [8,28,42,70]
private abbrev R := [56,196,294,490]
private abbrev L := [224,280,294,336,392,490,504,1372]
private abbrev fee : ℚ := 658457/4060000 - 59/50 * (8126/1000000)
private abbrev slope : ℚ := 24/145 * (118/101)

set_option maxHeartbeats 15000000

private theorem threshold : Threshold {8,16,24,28,32,40} S
    {8,16,24,28,32,40,42,48,56,64,70,72,80,84,96,112} 113 fee slope := by
  decide +kernel

private theorem late : LiftRow R [] L 224 ∧ upper L R ≤ 23/1740 := by decide +kernel

variable {n p : ℕ}

private theorem sums {D M E : Finset ℕ} {β γ ξ : ℚ} (W : Fifth n p)
    (hD : density (theta n) D id ≤ 13/84)
    (hE : ∀ d ∈ E, d ∈ M ∨ 56 ∣ d ∧ 224 ≤ d)
    (he : ∀ d ∈ E, d ∣ n)
    (hM : ∀ d ∈ M, d ∣ n ∧ ByList R d ∧ 7 * (d:ℚ)⁻¹ ≤ β)
    (hb : 0 ≤ β) (hg : β ≤ γ) (hx : γ ≤ ξ) : EnrichedPrice n D M E β γ ξ := by
  have bound {T : Finset ℕ} {A : List ℕ} {m : ℕ} (ht : LiftRow R [] A m)
      (hd : ∀ d ∈ T, d ∣ n ∧ ByList R d ∧ m ≤ d) :
      density (theta n) T id ≤ upper A R := (W.lift_two (D := ∅) ht (by simp) hd).2
  have step {a b v : ℚ} (ha : density (theta n) M id ≤ a) (hc : density (theta n) E id ≤ b)
      (hv : v ≤ β) (hf : 13/84 + 101/100*a + 17/100*b + 3/10000 ≤ 24/145*(1+59/50*v)) :
      EnrichedPrice n D M E β γ ξ := by
    unfold EnrichedPrice
    linarith only [hf,hv,hD,ha,hc,hg,hx,W.rate_lb,mul_le_mul_of_nonneg_right W.rate_lb hb,
      mul_le_mul_of_nonneg_right W.rate_lb (hb.trans hg),
      mul_le_mul_of_nonneg_right W.rate_lb (hb.trans (hg.trans hx))]
  have ecover {m : ℕ} (hm : m ≤ 224) (hl : ∀ d ∈ M, m ≤ d) :
      ∀ d ∈ E, d ∣ n ∧ ByList R d ∧ m ≤ d := by
    intro d hd
    refine ⟨he d hd,?_⟩
    rcases hE d hd with h | h
    · exact ⟨(hM d h).2.1,hl d h⟩
    exact ⟨⟨56,by decide,h.1⟩,hm.trans h.2⟩
  have emax (hl : ∀ d ∈ M, 224 ≤ d) : density (theta n) E id ≤ 23/1740 :=
    (bound late.1 (ecover le_rfl hl)).trans late.2
  rcases M.eq_empty_or_nonempty with h0 | h
  · exact step (a := 0) (by simp [h0,density,avg_const,flag]) (emax (by simp [h0])) hb (by norm_num)
  let d := M.min' h
  have hd : d ∈ M := min'_mem _ _
  have hl : ∀ a ∈ M, d ≤ a := fun a hh => min'_le M _ hh
  have hr (a : ℕ) (ha : a ∈ M) : ∃ t, a = 7*t ∧ ByList S t := by
    have := (hM a ha).2.1
    have h7 : 7 ∣ a := by
      simp [ByList,R,or_and_right,exists_or] at this
      omega
    obtain ⟨t,rfl⟩ := h7
    refine ⟨t,rfl,?_⟩
    simp [ByList,S,R,or_and_right,exists_or] at this ⊢
    omega
  obtain ⟨t,ht,hs⟩ := hr _ hd
  have hp : 0 < t := by have := Nat.pos_of_dvd_of_pos (hM d hd).1 W.pos;omega
  have hv := (hM d hd).2.2
  rw [ht,Nat.cast_mul,mul_inv,← mul_assoc] at hv
  norm_num at hv
  have early (A : List ℕ) (hA : LiftRow R [] A (7*t)) (hu : 7*t ≤ 224)
      (hc : 13/84 + 101/100*upper A R + 17/100*upper A R + 3/10000 ≤
        24/145*(1+59/50*(t:ℚ)⁻¹)) : EnrichedPrice n D M E β γ ξ := by
    have hh := fun a h => ht.ge.trans (hl a h)
    exact step (bound hA (fun a h => ⟨(hM a h).1,(hM a h).2.1,hh a h⟩))
      (bound hA (ecover hu hh)) hv hc
  by_cases hearly : t ≤ 32
  · have hh : t = 8 ∨ t = 16 ∨ t = 24 ∨ t = 28 ∨ t = 32 := by
      simp [ByList,S,or_and_right,exists_or] at hs
      omega
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact early [56,196,294] (by decide +kernel) (by decide) (by decide +kernel)
    · exact early [112,168,196,294] (by decide +kernel) (by decide) (by decide +kernel)
    · exact early [168,196,224,280,294] (by decide +kernel) (by decide) (by decide +kernel)
    · exact early [196,224,280,294,336,504] (by decide +kernel) (by decide) (by decide +kernel)
    exact early L late.1 (by decide) (by decide +kernel)
  have he' := emax (fun a h => by have := hl a h;omega)
  by_cases h40 : t = 40
  · subst t
    have hr : LiftRow R [] [280,294,336,392,448,490,504,1372] (7*40) := by decide +kernel
    exact step (bound hr (fun a h => ⟨(hM a h).1,(hM a h).2.1,ht.ge.trans (hl a h)⟩)) he' hv
      (by decide +kernel)
  have hc := charge_ordinary (D := M) W.pos W.pad W.rate_lb threshold (by unfold slope;norm_num)
    hp hs (by simp;omega) (fun a h => ⟨(hM a h).1,ht.ge.trans (hl a h),hr a h⟩)
  have hh := theta_le_cost (d := id) (S := M) W.pos W.h10 (fun a h => (hM a h).1)
  rw [image_id] at hh
  refine step (hh.trans hc) he' hv ?_
  unfold fee slope
  linarith

end HerzogSchonheim.Exponents.Family
