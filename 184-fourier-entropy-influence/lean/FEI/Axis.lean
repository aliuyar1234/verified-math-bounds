module

public import FEI.AxisBase

/-! Extracting any coordinate preserves the product spectrum. Restrictions
are represented on the original cube with an unused coordinate. -/
@[expose] public section
noncomputable section
namespace FEI.Axis
open Cube Finset Real
open scoped Classical
variable {a : Cube}

theorem bias_flow (i : Axis a) (q : Law a) (t : ℝ) :
    i.bias (flow a q t) = bitFlow (i.bias q) t := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i with
    | inl i => exact ha i p
    | inr i => exact hb i q

theorem law_flow (i : Axis a) (q : Law a) (t : ℝ) :
    i.law (flow a q t) = flow i.rest (i.law q) t := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i with
    | inl i => exact Prod.ext (ha i p) rfl
    | inr i => exact Prod.ext rfl (hb i q)

theorem bias_fair (i : Axis a) : i.bias (fair a) = fair bit := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i

theorem law_fair (i : Axis a) : i.law (fair a) = fair i.rest := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    cases i with
    | inl i => exact Prod.ext (ha i) rfl
    | inr i => exact Prod.ext rfl (hb i)

theorem bias_open (i : Axis a) (q : Law a) (hq : OpenLaw a q) :
    0 < (i.bias q).val ∧ (i.bias q).val < 1 := by
  induction a with
  | unit => exact nomatch i
  | bit => exact hq
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i with
    | inl i => exact ha i p hq.1
    | inr i => exact hb i q hq.2

theorem law_open (i : Axis a) (q : Law a) (hq : OpenLaw a q) :
    OpenLaw i.rest (i.law q) := by
  induction a with
  | unit => exact nomatch i
  | bit => trivial
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i with
    | inl i => exact ⟨ha i p hq.1,hq.2⟩
    | inr i => exact ⟨hq.1,hb i q hq.2⟩

theorem free_set (i : Axis a) (r : Pins a) (z : Bool) :
    free a (i.set r z) < free a r ∨ i.set r z = r := by
  induction a with
  | unit => exact nomatch i
  | bit => cases r <;> simp [set,free]
  | pair a b ha hb =>
    obtain ⟨r,s⟩ := r
    cases i with
    | inl i =>
      rcases ha i r with h|h
      · exact Or.inl (Nat.add_lt_add_right h _)
      · exact Or.inr (Prod.ext h rfl)
    | inr i =>
      rcases hb i s with h|h
      · exact Or.inl (Nat.add_lt_add_left h _)
      · exact Or.inr (Prod.ext rfl h)

theorem pin_set (i : Axis a) (r : Pins a) (z w : Bool) (x : i.rest.X) :
    pin a (i.set r z) (i.split.symm (w,x)) = pin a r (i.split.symm (z,x)) := by
  induction a with
  | unit => exact nomatch i
  | bit => cases r <;> rfl
  | pair a b ha hb =>
    obtain ⟨r,s⟩ := r
    cases i with
    | inl i => exact Prod.ext (ha i r x.1) rfl
    | inr i => exact Prod.ext rfl (hb i s x.2)

theorem slice_set (i : Axis a) (f : Fn a) (r : Pins a) (z w : Bool) :
    i.slice (restrict f (i.set r z)) w = i.slice (restrict f r) z := by
  funext x
  exact congrArg f (i.pin_set r z w x)

theorem slice_eq (i : Axis a) (f : Fn a) (r : Pins a) (z : Bool)
    (h : i.set r z = r) :
    i.slice (restrict f r) false = i.slice (restrict f r) true := by
  have he := (i.slice_set f r z false).trans (i.slice_set f r z true).symm
  rwa [h] at he

theorem slice_boolean (i : Axis a) {f : Fn a} (hf : Boolean f) (z : Bool) :
    Boolean (i.slice f z) := fun x => hf (i.split.symm (z,x))

theorem nil_split (i : Axis a) : i.split a.nil = (bit ⊗ᶜ i.rest).nil := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    cases i with
    | inl i =>
      exact congrArg (fun z : Bool × i.rest.X => (z.1,z.2,b.nil)) (ha i)
    | inr i =>
      exact congrArg (fun z : Bool × i.rest.X => (z.1,a.nil,z.2)) (hb i)

theorem size_split (i : Axis a) (s : a.X) :
    a.size s = (bit ⊗ᶜ i.rest).size (i.split s) := by
  induction a with
  | unit => exact nomatch i
  | bit => exact (add_zero _).symm
  | pair a b ha hb =>
    obtain ⟨s,t⟩ := s
    cases i with
    | inl i =>
      change a.size s + b.size t =
        bit.size (i.split s).1 + (i.rest.size (i.split s).2 + b.size t)
      rw [ha i s,← add_assoc]
      rfl
    | inr i =>
      change a.size s + b.size t =
        bit.size (i.split t).1 + (a.size s + i.rest.size (i.split t).2)
      rw [hb i t,add_left_comm (bit.size _)]
      rfl

theorem ν_split (i : Axis a) (q : Law a) (s : a.X) :
    ν a q s = ν (bit ⊗ᶜ i.rest) (i.bias q,i.law q) (i.split s) := by
  induction a with
  | unit => exact nomatch i
  | bit => exact (mul_one _).symm
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    obtain ⟨s,t⟩ := s
    cases i with
    | inl i =>
      change ν a p s * ν b q t =
        ν bit (i.bias p) (i.split s).1 * (ν i.rest (i.law p) (i.split s).2 * ν b q t)
      rw [ha i p s,← mul_assoc]
      rfl
    | inr i =>
      change ν a p s * ν b q t =
        ν bit (i.bias q) (i.split t).1 * (ν a p s * ν i.rest (i.law q) (i.split t).2)
      rw [hb i q t,mul_left_comm (ν bit _ _)]
      rfl

theorem kernel_split (i : Axis a) (q : Law a) (s x : a.X) :
    kernel a q s x = kernel (bit ⊗ᶜ i.rest) (i.bias q,i.law q) (i.split s) (i.split x) := by
  induction a with
  | unit => exact nomatch i
  | bit => exact (mul_one _).symm
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    obtain ⟨s,t⟩ := s
    obtain ⟨x,y⟩ := x
    cases i with
    | inl i =>
      change kernel a p s x * kernel b q t y =
        kernel bit (i.bias p) (i.split s).1 (i.split x).1 *
          (kernel i.rest (i.law p) (i.split s).2 (i.split x).2 * kernel b q t y)
      rw [ha i p s x,← mul_assoc]
      rfl
    | inr i =>
      change kernel a p s x * kernel b q t y =
        kernel bit (i.bias q) (i.split t).1 (i.split y).1 *
          (kernel a p s x * kernel i.rest (i.law q) (i.split t).2 (i.split y).2)
      rw [hb i q t y,mul_left_comm (kernel bit _ _ _)]
      rfl

theorem pull_apply (i : Axis a) (f : Fn a) (x : Bool × i.rest.X) :
    i.pull f x = f (i.split.symm x) := by
  obtain ⟨z,x⟩ := x
  cases z <;> rfl

theorem pull_split (i : Axis a) (f : Fn a) (x : a.X) : i.pull f (i.split x) = f x := by
  rw [pull_apply,Equiv.symm_apply_apply]

theorem pull_sign (i : Axis a) (f : Fn a) : i.pull (sign f) = sign (i.pull f) := by
  funext x
  rw [pull_apply,sign,sign,pull_apply]

theorem U_split (i : Axis a) (q : Law a) (f : Fn a) (s : a.X) :
    U q f s = U (i.bias q,i.law q) (i.pull f) (i.split s) := by
  unfold U
  apply Fintype.sum_equiv i.split
  intro x
  rw [pull_split,kernel_split i]

theorem P_split (i : Axis a) (q : Law a) (f : Fn a) (s : a.X) :
    P q f s = P (i.bias q,i.law q) (i.pull f) (i.split s) := by
  rw [P,P,i.ν_split,i.U_split]

theorem V_split (i : Axis a) (q : Law a) (f : Fn a) :
    V q f = V (i.bias q,i.law q) (mux (i.slice f false) (i.slice f true)) := by
  rw [V,V,i.P_split,i.pull_sign,i.nil_split]
  rfl

theorem D_split (i : Axis a) (q : Law a) (f : Fn a) :
    D q f = D (i.bias q,i.law q) (mux (i.slice f false) (i.slice f true)) := by
  unfold D deg
  apply Fintype.sum_equiv i.split
  intro s
  rw [i.size_split,i.P_split,i.pull_sign]
  rfl

theorem Delta_split (i : Axis a) (q : Law a) (f : Fn a) :
    Delta q f = Delta (i.bias q,i.law q) (mux (i.slice f false) (i.slice f true)) := by
  rw [Delta,Delta,i.D_split,i.V_split]

theorem Hplus_split (i : Axis a) (q : Law a) (f : Fn a) :
    Hplus q f = Hplus (i.bias q,i.law q) (mux (i.slice f false) (i.slice f true)) := by
  unfold Hplus
  congr 1
  apply Fintype.sum_equiv i.split
  intro s
  have hn : i.split s = (bit ⊗ᶜ i.rest).nil ↔ s = a.nil := by
    rw [← i.nil_split,Equiv.apply_eq_iff_eq]
  rw [i.P_split,i.ν_split,i.pull_sign,hn]
  rfl

theorem nats_split (i : Axis a) (q : Law a) (f : Fn a) :
    nats q f = nats (i.bias q,i.law q) (mux (i.slice f false) (i.slice f true)) := by
  rw [nats,nats,i.Hplus_split]

theorem V_set (i : Axis a) (q : Law a) (f : Fn a) (r : Pins a) (z : Bool) :
    V q (restrict f (i.set r z)) = V (i.law q) (i.slice (restrict f r) z) := by
  rw [i.V_split,i.slice_set,i.slice_set,mux_V]
  ring

private theorem delta_dummy (p : Bias) (q : Law a) (u : Fn a) :
    Delta (p,q) (mux u u) = Delta q u := by
  have he : pivotMass q u u = 0 := by
    have hz : (fun y => diff u u y ^ 2) = fun _ => (0:ℝ) := by
      funext y
      simp [diff]
    rw [pivotMass,hz,mean,U_const,ite_eq_left rfl]
  have h := pivotal_deficit p q u u
  rw [J,he] at h
  linarith only [h]

theorem Delta_set (i : Axis a) (q : Law a) (f : Fn a) (r : Pins a) (z : Bool) :
    Delta q (restrict f (i.set r z)) = Delta (i.law q) (i.slice (restrict f r) z) := by
  rw [i.Delta_split,i.slice_set,i.slice_set,delta_dummy]

private theorem nats_dummy (p : Bias) (q : Law a) (u : Fn a) :
    nats (p,q) (mux u u) = nats q u := by
  have hd (x : ℝ) : pairDrop p x x = 0 := by
    rw [pairDrop,show (1-p.val)*x+p.val*x = x by ring,_root_.sub_self]
    simp only [zero_div,show G 0 = 0 by simp [G]]
    ring
  have h := pivotal_entropy p q u u
  simp only [_root_.sub_self,show G 0 = 0 by simp [G],hd,mul_zero,ite_self,sum_const_zero] at h
  linarith only [h]

theorem nats_set (i : Axis a) (q : Law a) (f : Fn a) (r : Pins a) (z : Bool) :
    nats q (restrict f (i.set r z)) = nats (i.law q) (i.slice (restrict f r) z) := by
  rw [i.nats_split,i.slice_set,i.slice_set,nats_dummy]

theorem Hplus_set (i : Axis a) (q : Law a) (f : Fn a) (r : Pins a) (z : Bool) :
    Hplus q (restrict f (i.set r z)) = Hplus (i.law q) (i.slice (restrict f r) z) :=
  mul_right_cancel₀ log2pos.ne' (i.nats_set q f r z)

end FEI.Axis
