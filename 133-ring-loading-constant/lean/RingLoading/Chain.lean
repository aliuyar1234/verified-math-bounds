import RingLoading.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The parity of the large-up count and the endpoint order forces two walks to meet within the required splice tolerance. -/

namespace RingLoading

def Safe (z x : ℝ) : Prop := (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ 1-z-x ∧ 1-z-x ≤ 1)

def Pieces (m : ℕ) (u v : Seq) (z t : ℝ) : Prop :=
  ∃ (Q P : Walk m u v) (j : ℕ), j ≤ m ∧
    |Q.p 0 + P.p m + z - 1| + |Q.p j - P.p j| ≤ t

private theorem bit_switch {m u v h z ε} (hd : Sizes m u v) (reg : Regular m u v h)
    (hh : 0 ≤ h) (he : 0 ≤ ε) (bad : ¬ Pieces m u v z (h+ε)) (P Q : Walk m u v)
    (anchor : |Q.p 0 - (1-z-P.p m)| ≤ ε)
    (hf : Forward P ∨ Forward Q)
    (mode : (Backward P ∨ Backward Q) ∨ (Forward P ∧ Forward Q ∧ |P.p 0-Q.p 0| ≤ 1-h)) :
    (upCount h P m + orderBit (1-z-P.p m) (P.p 0)) % 2 ≠
    (upCount h Q m + orderBit (1-z-Q.p m) (Q.p 0)) % 2 := by
  have far (V : Walk m u v) : h+ε < |V.p 0 + V.p m + z - 1| := by
    by_contra! H
    exact bad ⟨V,V,0,Nat.zero_le _,by simpa using H⟩
  have sep : separated h P Q := by
    intro k hk
    by_contra! H
    apply bad
    refine ⟨Q,P,k,hk,?_⟩
    rw [abs_sub_comm (Q.p k), show Q.p 0+P.p m+z-1 = Q.p 0-(1-z-P.p m) by ring]
    linarith
  have ident := order_identity hh hd reg sep hf (mode.imp_right
    (fun ⟨f,g,d⟩ => forward_gap hd f g sep d))
  have A := abs_le.mp anchor
  have fP := lt_abs.mp (far P)
  have fQ := lt_abs.mp (far Q)
  unfold orderBit at ident ⊢
  rcases fP with hp | hp <;> rcases fQ with hq | hq <;>
    split_ifs at ident ⊢ <;> first | linarith | omega

theorem chain {m u v h z} (hd : Sizes m u v) (reg : Regular m u v h)
    (hh : 0 ≤ h) (W : Walk m u v) (fw : Forward W)
    (sa : Safe z (W.p 0)) (sb : Safe z (1-z-W.p m))
    (dist : |W.p 0-(1-z-W.p m)| ≤ 1-h) {ε : ℝ} (he : 0 < ε) :
    Pieces m u v z (h+ε) := by
  classical
  by_contra bad
  let a := W.p 0
  let b := 1-z-W.p m
  have sa' : Safe z a := sa
  have sb' : Safe z b := sb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  let N := n+1
  have hn' : 0 < (N : ℝ) := by dsimp [N]; positivity
  let δ := (b-a)/(N : ℝ)
  have hδ : (N : ℝ)*δ = b-a := by
    dsimp [δ]; exact mul_div_cancel₀ _ (ne_of_gt hn')
  have small : |δ| ≤ ε := by
    have H : 1 / (N : ℝ) < ε := by simpa [N] using hn
    have H' := (div_lt_iff₀ hn').mp H
    have A := sa'.1
    have B := sb'.1
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hn').mp
      nlinarith
    · apply (mul_le_mul_iff_right₀ hn').mp
      nlinarith
  let x (i : ℕ) := a + (i:ℝ)*δ
  have x0 : x 0 = a := by simp [x]
  have xN : x N = b := by dsimp [x]; linarith
  have dx (i : ℕ) : x (i+1)-x i = δ := by simp [x]; ring
  have xsafe (i : ℕ) (hi : i ≤ N) : Safe z (x i) := by
    have I : (i:ℝ) ≤ (N:ℝ) := by exact_mod_cast hi
    have I0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    have A := sa'.1; have A' := sa'.2
    have B := sb'.1; have B' := sb'.2
    dsimp [Safe,x]
    rcases le_total 0 δ with H | H
    · have h₁ := mul_le_mul_of_nonneg_right I H
      have h₂ := mul_nonneg I0 H
      constructor <;> constructor <;> linarith
    · have h₁ := mul_le_mul_of_nonpos_right I H
      have h₂ := mul_nonpos_of_nonneg_of_nonpos I0 H
      constructor <;> constructor <;> linarith
  have fex (i : ℕ) : ∃ V : Walk m u v, Forward V ∧
      (i ≤ N → V.p 0 = x i) ∧ (i = 0 → V = W) := by
    by_cases hz : i = 0
    · subst i; exact ⟨W, fw, fun _ => x0.symm, fun _ => rfl⟩
    by_cases hi : i ≤ N
    · obtain ⟨V,F,S⟩ := forward_exists hd (xsafe i hi).1
      exact ⟨V,F,fun _ => S,fun e => (hz e).elim⟩
    · exact ⟨W, fw,fun c => (hi c).elim,fun e => (hz e).elim⟩
  choose F hf hstart hfirst using fex
  let color (V : Walk m u v) := (upCount h V m + orderBit (1-z-V.p m) (V.p 0)) % 2
  have adjacent (i : ℕ) (hi : i < N) : color (F i) = color (F (i+1)) := by
    obtain ⟨B,hB,endB⟩ := backward_exists hd (xsafe i (by omega)).2
    have sw (k : ℕ) (hk : k ≤ N) (d : |x k - x i| ≤ ε) : color B ≠ color (F k) := by
      apply bit_switch hd reg hh he.le bad B (F k) _ (Or.inr (hf k)) (Or.inl (Or.inl hB))
      rw [hstart k hk,endB]
      convert d using 2; ring
    have e₁ := sw i (by omega) (by simpa using he.le)
    have e₂ := sw (i+1) (by omega) (by rwa [dx])
    dsimp [color] at e₁ e₂ ⊢
    omega
  have mono (i : ℕ) (hi : i ≤ N) : color (F 0) = color (F i) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (adjacent i (by omega))
  have startN : (F N).p 0 = b := (hstart N le_rfl).trans xN
  have final := bit_switch hd reg hh he.le bad W (F N)
    (by rw [startN]; simpa [b] using he.le) (Or.inl fw)
    (Or.inr ⟨fw,hf N,by rwa [startN]⟩)
  apply final
  change color W = color (F N)
  rw [← hfirst 0 rfl]
  exact mono N le_rfl

end RingLoading
