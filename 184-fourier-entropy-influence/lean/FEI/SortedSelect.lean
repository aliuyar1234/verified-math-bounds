module

public import FEI.AxisBase
public import FEI.SliceMass

/-! Selection on an ordered gate. Only the first five coordinates have
a central binomial probability larger than 5/16. Their excesses total 19/16. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube
open scoped Classical
variable {a : Cube}

private def position : {a : Cube} → Axis a → ℕ
  | unit, i => nomatch i
  | bit, _ => 0
  | pair a _, .inl i => position (a := a) i
  | pair a b, .inr i => a.n + position (a := b) i

private def allowance : ℕ → ℝ
  | 0 => 0
  | 1 => 11/16
  | 2 => 14/16
  | 3 => 17/16
  | 4 => 18/16
  | _+5 => 19/16

private def fee (n : ℕ) := allowance (n+1) - allowance n

private theorem allowance_le (n : ℕ) : allowance n ≤ 19/16 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 => norm_num [allowance]

private theorem fee_nn (n : ℕ) : 0 ≤ fee n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 => norm_num [fee,allowance]

private theorem central_small {j : ℕ} (hj : 3 ≤ j) : central j ≤ 5/16 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [central,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
  | succ j _ ih =>
    apply le_trans _ ih
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*j+2 by positivity)
    linarith only [central_step j,central_positive j]

private theorem cap_fee (n : ℕ) : cap n ≤ 5/16 + fee n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
    norm_num [cap,central,Nat.centralBinom_eq_two_mul_choose,Nat.choose,fee,allowance]
  | j+5 =>
    exact (central_small (by omega : 3 ≤ (j+5+1)/2)).trans (le_add_of_nonneg_right (fee_nn _))

private theorem sum_append_axis (F : Axis (a ⊗ᶜ bit) → ℝ) :
    (∑ i, F i) = (∑ i : Axis a, F (.inl i)) + F (.inr ()) := by
  rw [Fintype.sum_sum_type]
  change _ + (∑ i : Unit, F (.inr i)) = _
  simp

private theorem fee_total (ha : Ladder a) :
    (∑ i : Axis a, fee (position i)) = allowance a.n := by
  induction ha with
  | start => simp [Axis,Cube.n,allowance]
  | @step a _ ih =>
    rw [sum_append_axis]
    change (∑ i : Axis a, fee (position i)) + fee (a.n+0) = allowance (a.n+1)
    rw [ih, Nat.add_zero, fee]
    ring

private def piv (f : Fn a) (i : Axis a) :=
  pivotMass (fair i.rest) (i.slice f false) (i.slice f true)

private theorem piv_old (u v : Fn a) (i : Axis a) :
    piv (appendBit u v) (.inl i) = (piv u i + piv v i)/2 := by
  unfold piv pivotMass
  rw [mean_fair,mean_fair,mean_fair]
  refine Eq.trans ?_ (append_avg (a := i.rest)
    (fun s => diff (i.slice u false) (i.slice u true) s ^ 2)
    (fun s => diff (i.slice v false) (i.slice v true) s ^ 2))
  apply congrArg (avg (c := i.rest ⊗ᶜ bit))
  funext ⟨s,z⟩
  cases z <;> rfl

private theorem piv_new (u v : Fn a) :
    piv (appendBit u v) (.inr ()) = avg (c := a) (fun s => diff u v s ^ 2) := by
  rw [piv,pivotMass,mean_fair]
  change avg (c := a ⊗ᶜ unit) (fun x => diff u v x.1 ^ 2) = _
  rw [avg_pair]
  simp only [avg_unit]

private def premium (f : Fn a) := ∑ i : Axis a, fee (position i) * piv f i

private theorem premium_step (u v : Fn a) :
    premium (appendBit u v) = (premium u + premium v)/2 +
      fee a.n * avg (c := a) (fun s => diff u v s ^ 2) := by
  rw [premium,sum_append_axis,piv_new]
  simp only [position,Nat.add_zero]
  congr 1
  conv_rhs => rw [premium,premium,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [piv_old]
  ring

private theorem variance_premium {f : Fn a} (hf : SortedGate f) :
    V (fair a) f ≤ 5/16 * I f + premium f := by
  induction hf with
  | start x hx =>
    rw [V_eq,mean_fair,avg_const,I,deg,sum_unit]
    rcases hx with rfl|rfl <;> norm_num [size,premium,Axis]
  | @step a u v _ _ hs ih ik =>
    have h₀ : 0 ≤ avg v - avg u := by
      rw [← avg_sub]
      exact div_nonneg (sum_nonneg fun x _ => sub_nonneg.mpr (hs.mono x)) (by positivity)
    have h₁ := hs.cap_bound.trans (mul_le_mul_of_nonneg_right (cap_fee a.n) h₀)
    rw [append_V,append_I,premium_step]
    simp only [hs.diffSq,avg_sub]
    linarith only [ih,ik,h₁]

theorem SortedGate.select {f : Fn a} (hf : SortedGate f)
    (h : 50 * I f < 103 * V (fair a) f) :
    ∃ i : Axis a, 3/10 * V (fair a) f ≤
      pivotMass (fair i.rest) (i.slice f false) (i.slice f true) := by
  by_contra hn
  have hall (i : Axis a) : piv f i ≤ 3/10 * V (fair a) f :=
    le_of_lt (lt_of_not_ge (fun hx => hn ⟨i,hx⟩))
  have he : premium f ≤ (19/16) * (3/10 * V (fair a) f) := by
    have hh := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hall i) (fee_nn (position i)))
    rw [← sum_mul,fee_total hf.ladder] at hh
    have hz : 0 ≤ V (fair a) f := by linarith [I_nn f]
    exact hh.trans (mul_le_mul_of_nonneg_right (allowance_le _) (by positivity))
  linarith only [variance_premium hf,he,h]

end FEI
