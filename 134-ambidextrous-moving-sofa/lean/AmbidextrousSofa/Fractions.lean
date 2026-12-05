import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AmbidextrousSofa.Ordered

/-- Leaving fractions unreduced keeps large rational certificates in integer arithmetic. -/
structure Frac where
  num : ℤ
  den : ℤ
  pos : 0 < den

namespace Frac

def ofPair (n : ℤ) (d : ℕ) : Frac := ⟨n,(d:ℤ)+1,by omega⟩
instance (n : ℕ) : OfNat Frac n := ⟨⟨n,1,by decide⟩⟩
instance : Inhabited Frac := ⟨0⟩
instance : Add Frac := ⟨fun a b => ⟨a.num*b.den+b.num*a.den,a.den*b.den,mul_pos a.pos b.pos⟩⟩
instance : Neg Frac := ⟨fun a => ⟨-a.num,a.den,a.pos⟩⟩
instance : Sub Frac := ⟨fun a b => a + -b⟩
instance : Mul Frac := ⟨fun a b => ⟨a.num*b.num,a.den*b.den,mul_pos a.pos b.pos⟩⟩
def inv (a : Frac) : Frac :=
  if h : 0<a.num then ⟨a.den,a.num,h⟩ else if h : a.num<0 then ⟨-a.den,-a.num,neg_pos.mpr h⟩ else 0
instance : Div Frac := ⟨fun a b => a * inv b⟩
def le (a b : Frac) : Bool := a.num*b.den ≤ b.num*a.den
def lt (a b : Frac) : Bool := a.num*b.den < b.num*a.den
def eqv (a b : Frac) : Bool := a.num*b.den == b.num*a.den
def bot (a b : Frac) := if le a b then a else b
def top (a b : Frac) := if le a b then b else a

noncomputable def val (a : Frac) : ℝ := (a.num:ℝ)/(a.den:ℝ)
theorem den_pos (a : Frac) : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
@[simp] theorem val_nat (n : ℕ) : val (OfNat.ofNat n : Frac)=(n:ℝ) := by
  change ((n:ℤ):ℝ)/((1:ℤ):ℝ) = _
  simp
@[simp] theorem val_add (a b : Frac) : val (a+b)=val a+val b := by
  change (((a.num*b.den+b.num*a.den:ℤ):ℝ))/((a.den*b.den:ℤ):ℝ)=_
  push_cast
  unfold val
  field_simp [ne_of_gt (den_pos a),ne_of_gt (den_pos b)]
@[simp] theorem val_neg (a : Frac) : val (-a)= -val a := by
  change ((-a.num:ℤ):ℝ)/(a.den:ℝ)=_
  simp [val,neg_div]
@[simp] theorem val_sub (a b : Frac) : val (a-b)=val a-val b := by
  change val (a + -b)=_
  simp [sub_eq_add_neg]
@[simp] theorem val_mul (a b : Frac) : val (a*b)=val a*val b := by
  change ((a.num*b.num:ℤ):ℝ)/((a.den*b.den:ℤ):ℝ)=_
  simp [val,mul_div_mul_comm]
@[simp] theorem val_inv (a : Frac) : val (inv a)=(val a)⁻¹ := by
  unfold inv
  split_ifs with hp hn
  · simp [val]
  · simp [val]
  · have hh : a.num=0 := by omega
    change ((0:ℤ):ℝ)/((1:ℤ):ℝ) = _
    simp [val,hh]
@[simp] theorem val_div (a b : Frac) : val (a/b)=val a/val b := by
  change val (a*inv b)=_
  simp [div_eq_mul_inv]
@[simp] theorem le_true {a b : Frac} : le a b=true ↔ val a ≤ val b := by
  simp only [le,decide_eq_true_eq,val,div_le_div_iff₀ (den_pos a) (den_pos b)]
  exact_mod_cast Iff.rfl
@[simp] theorem lt_true {a b : Frac} : lt a b=true ↔ val a < val b := by
  simp only [lt,decide_eq_true_eq,val,div_lt_div_iff₀ (den_pos a) (den_pos b)]
  exact_mod_cast Iff.rfl
@[simp] theorem eqv_true {a b : Frac} : eqv a b=true ↔ val a = val b := by
  simp only [eqv,beq_iff_eq,val,div_eq_div_iff (den_pos a).ne' (den_pos b).ne']
  exact_mod_cast Iff.rfl
@[simp] theorem val_bot (a b : Frac) : val (bot a b)=min (val a) (val b) := by
  unfold bot
  split_ifs with h
  · exact (min_eq_left (le_true.mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun hh => h (le_true.mpr hh)))).symm
@[simp] theorem val_top (a b : Frac) : val (top a b)=max (val a) (val b) := by
  unfold top
  split_ifs with h
  · exact (max_eq_right (le_true.mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun hh => h (le_true.mpr hh)))).symm
end Frac
end AmbidextrousSofa.Ordered
