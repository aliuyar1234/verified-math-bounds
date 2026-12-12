module

public import FEI.Axis
public import FEI.AxisCost

/-! The sum of one-coordinate quantities, in the unnormalised Walsh convention. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Finset Real
open scoped Classical
variable {a b : Cube}

private def across (q : Law a) (p : Fn a) (F : Bias → ℝ → ℝ → ℝ) :=
  ∑ i : Axis a, ∑ s : i.rest.X, F (i.bias q) (i.slice p false s) (i.slice p true s)

private theorem across_pair (q : Law a) (r : Law b) (p : Fn (a ⊗ᶜ b)) (F : Bias → ℝ → ℝ → ℝ) :
    across (q,r) p F = (∑ t : b.X, across q (fun s => p (s,t)) F) +
      (∑ s : a.X, across r (fun t => p (s,t)) F) := by
  unfold across
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    exact sum_pair (a := i.rest) (b := b) (fun (s,t) =>
      F (i.bias q) (i.slice (fun x => p (x,t)) false s) (i.slice (fun x => p (x,t)) true s))
  · conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_pair (a := a) (b := i.rest) (fun (s,t) =>
      F (i.bias r) (i.slice (fun y => p (s,y)) false t) (i.slice (fun y => p (s,y)) true t))

private theorem across_bit (q : Bias) (p : Fn bit) (F : Bias → ℝ → ℝ → ℝ) :
    across q p F = F q (p false) (p true) := by
  change (∑ _ : Unit, ∑ _ : Unit, F q (p false) (p true)) = _
  simp

private theorem across_unit (q : Law unit) (p : Fn unit) (F : Bias → ℝ → ℝ → ℝ) :
    across q p F = 0 := by
  unfold across
  simp [Axis]

private theorem across_deg (q : Law a) (p : Fn a) : across q p (fun _ _ y => y) = deg p := by
  induction a with
  | unit => rw [across_unit,deg,sum_unit]; simp [size]
  | bit => rw [across_bit,deg,sum_bit]; simp [size]
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    rw [across_pair]
    simp only [ha,hb,deg]
    rw [sum_pair (a := a) (b := b),sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [← sum_add_distrib]
    simp [size,add_mul]

private theorem across_conditional (q : Law a) (p : Fn a) :
    across q p (fun _ x y => ent x + ent y - ent (x+y)) = conditional a p := by
  induction a with
  | unit => rw [across_unit,conditional]
  | bit => rw [across_bit,conditional,entropy,sum_bit,sum_bit]
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    rw [across_pair,conditional]
    simp only [ha,hb]

private theorem axis_singletons (p : Fn a) :
    (∑ i : Axis a, i.slice p true i.rest.nil) = levelOne p := by
  induction a with
  | unit => rw [levelOne,sum_unit]; simp [size,Axis]
  | bit => rw [levelOne,sum_bit]; simp [size,Axis,Axis.slice,Axis.split]; rfl
  | pair a b ha hb =>
    rw [Fintype.sum_sum_type,levelOne_pair,← ha,← hb]
    rfl

private theorem open_var (q : Law a) (hq : OpenLaw a q) (s : a.X) : 0 < ν a q s := by
  induction a with
  | unit => exact zero_lt_one
  | bit =>
    cases s
    · exact zero_lt_one
    · exact mul_pos (mul_pos (by norm_num) hq.1) (sub_pos.mpr hq.2)
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    obtain ⟨s,t⟩ := s
    exact mul_pos (ha q hq.1 s) (hb r hq.2 t)

private theorem across_ref (q : Law a) (p : Fn a) (hq : OpenLaw a q) :
    across q p (fun x _ y => y * log (bitVar x)) = ∑ s, p s * log (ν a q s) := by
  induction a with
  | unit => rw [across_unit,sum_unit]; simp [ν]
  | bit => rw [across_bit,sum_bit]; simp [ν,bitVar]
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    rw [across_pair]
    simp only [fun g => ha q g hq.1,fun g => hb r g hq.2]
    rw [sum_pair (a := a) (b := b),sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [ν,log_mul (open_var q hq.1 s).ne' (open_var r hq.2 t).ne',mul_add]

private theorem diff_mass (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :
    P (x,p) (sign (mux u v)) (true,s) = bitVar x * P p (diff u v) s := by
  have he : sign (mux u v) = mux (sign u) (sign v) := by
    funext ⟨z,y⟩
    cases z <;> simp [sign,mux]
  rw [P,he,(mux_U x p (sign u) (sign v) s).2,P,diff_U,ν]
  change bitVar x * ν a p s * _ = _
  ring

private theorem singleton_mass (x : Bias) (p : Law a) (u v : Fn a) :
    P (x,p) (sign (mux u v)) (true,a.nil) = bitVar x * (mean p v - mean p u)^2 := by
  rw [diff_mass,P_diff_nil]

private theorem cost_split (x : Bias) (p : Law a) (u v : Fn a) :
    let m := P (x,p) (sign (mux u v))
    let g := changeZero m 0
    coordCost x p u v =
      (∑ s : a.X, (ent (g (false,s)) + ent (g (true,s)) - ent (g (false,s) + g (true,s)))) +
      ent (m (true,a.nil)) + (∑ s : a.X, m (true,s) * log (bitVar x)) := by
  intro m g
  have hz : (∑ s : a.X, if s = a.nil then ent (m (true,a.nil)) else 0) = ent (m (true,a.nil)) := by simp
  rw [coordCost,← hz,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil
  · subst s
    simp only [g,changeZero,nil,Prod.mk.injEq,reduceCtorEq,false_and,ite_true,ite_false,
      show ent 0 = 0 by simp [ent],zero_add,_root_.sub_self,m]
    rw [singleton_mass x p u v,ent_mul,ent,ent,G]
    ring
  simp [g,changeZero,nil,hs,m]

private theorem split_sign_mass (i : Axis a) (q : Law a) (f : Fn a) (z : Bool) (s : i.rest.X) :
    i.slice (P q (sign f)) z s =
      P (i.bias q,i.law q) (sign (mux (i.slice f false) (i.slice f true))) (z,s) := by
  rw [Axis.slice,i.P_split,i.pull_sign,Equiv.apply_symm_apply]
  rfl

private theorem split_changed (i : Axis a) (q : Law a) (f : Fn a) (z : Bool) (s : i.rest.X) :
    i.slice (changeZero (P q (sign f)) 0) z s =
      changeZero (P (i.bias q,i.law q) (sign (mux (i.slice f false) (i.slice f true)))) 0 (z,s) := by
  have he : i.split.symm (z,s) = a.nil ↔ (z,s) = (bit ⊗ᶜ i.rest).nil := by
    rw [Equiv.symm_apply_eq,i.nil_split]
  rw [Axis.slice,changeZero,changeZero,he]
  by_cases h : (z,s) = (bit ⊗ᶜ i.rest).nil
  · simp only [h,ite_true]
  · simp only [ite_eq_right h]
    exact split_sign_mass i q f z s

theorem sum_axis_R (q : Law a) (f : Fn a) :
    (∑ i : Axis a, bitVar (i.bias q) *
      (mean (i.law q) (i.slice f true) - mean (i.law q) (i.slice f false))^2) = R q f := by
  rw [R,← axis_singletons]
  apply sum_congr rfl
  intro i _
  rw [split_sign_mass,singleton_mass]

theorem sum_axis_D (q : Law a) (f : Fn a) :
    (∑ i : Axis a, bitVar (i.bias q) *
      pivotMass (i.law q) (i.slice f false) (i.slice f true)) = D q f := by
  rw [D,← across_deg q,across]
  apply sum_congr rfl
  intro i _
  rw [pivotMass,← parseval_product (i.law q) (diff (i.slice f false) (i.slice f true)),mul_sum]
  apply sum_congr rfl
  intro s _
  rw [split_sign_mass,diff_mass]

theorem sum_axis_J (q : Law a) (f : Fn a) :
    (∑ i : Axis a, J (i.bias q) (i.law q) (i.slice f false) (i.slice f true)) =
      Delta q f + W q f := by
  simp only [J,mul_sub,sum_sub_distrib,sum_axis_D,sum_axis_R,Delta,W]
  ring

theorem sum_axis_cost (q : Law a) (f : Fn a) (hq : OpenLaw a q) :
    (∑ i : Axis a, coordCost (i.bias q) (i.law q) (i.slice f false) (i.slice f true)) =
      T q f := by
  rw [T,← across_conditional q,← axis_singletons,refLog,← across_ref q _ hq,across,across,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : i.slice (fun s => ent (P q (sign f) s)) true i.rest.nil =
      ent (i.slice (P q (sign f)) true i.rest.nil) := rfl
  simp only [cost_split,he,split_changed,split_sign_mass]

end FEI
