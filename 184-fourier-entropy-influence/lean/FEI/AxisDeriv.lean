module

public import FEI.AxisBase
public import FEI.Remainder
public import FEI.BitFlow

/-! The derivative along the full bias path is the sum of the derivatives
obtained by changing just one bias at a time. This follows by the chain rule
for polynomials and the continuously differentiable entropy atom. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Set
open scoped Classical
variable {a b : Cube}

namespace Axis

/-- Only the chosen bias moves with s. All other biases are frozen at t. -/
def along : {a : Cube} → Axis a → Law a → ℝ → ℝ → Law a
  | unit, i, _, _, _ => nomatch i
  | bit, _, p, _, s => bitFlow p s
  | pair a b, .inl i, (p,q), t, s => (along (a := a) i p t s, flow b q t)
  | pair a b, .inr i, (p,q), t, s => (flow a p t, along (a := b) i q t s)

theorem along_self (i : Axis a) (q : Law a) (t : ℝ) :
    i.along q t t = flow a q t := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i <;> simp only [along,flow,ha,hb]

theorem bias_along (i : Axis a) (q : Law a) (t s : ℝ) :
    i.bias (i.along q t s) = bitFlow (i.bias q) s := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i <;> simp only [along,bias,ha,hb]

theorem law_along (i : Axis a) (q : Law a) (t s : ℝ) :
    i.law (i.along q t s) = i.law (flow a q t) := by
  induction a with
  | unit => exact nomatch i
  | bit => rfl
  | pair a b ha hb =>
    obtain ⟨p,q⟩ := q
    cases i <;> simp only [along,law,flow,ha,hb] <;> rfl

end Axis

variable {q : Law a} {t : ℝ}

/-- The same family of slopes witnesses both the separate differentiability
and the value of the simultaneous derivative. -/
private def SplitFlow (q : Law a) (t : ℝ) (F : Law a → ℝ) : Prop :=
  ∃ d : Axis a → ℝ,
    HasDerivWithinAt (fun s => F (flow a q s)) (∑ i, d i) (Iio t) t ∧
    ∀ i : Axis a, HasDerivWithinAt (fun s => F (i.along q t s)) (d i) (Iio t) t

namespace SplitFlow
variable {F H : Law a → ℝ}

private theorem total (h : SplitFlow q t F) (d : Axis a → ℝ)
    (hd : ∀ i : Axis a, HasDerivWithinAt (fun s => F (i.along q t s)) (d i) (Iio t) t) :
    HasDerivWithinAt (fun s => F (flow a q s)) (∑ i, d i) (Iio t) t := by
  obtain ⟨g,hg,h'⟩ := h
  have he : d = g := funext fun i => (uniqueDiffWithinAt_Iio t).eq_deriv _ (hd i) (h' i)
  rwa [he]

private theorem const (c : ℝ) : SplitFlow q t (fun _ => c) := by
  refine ⟨fun _ => 0, ?_, fun _ => ?_⟩ <;> simp only [sum_const_zero] <;>
    exact hasDerivWithinAt_const _ _ _

private theorem sub (h : SplitFlow q t F) (k : SplitFlow q t H) :
    SplitFlow q t (fun p => F p - H p) := by
  obtain ⟨d,h₁,h₂⟩ := h
  obtain ⟨e,k₁,k₂⟩ := k
  refine ⟨fun i => d i - e i, ?_, fun i => (h₂ i).sub (k₂ i)⟩
  rw [sum_sub_distrib]
  exact h₁.sub k₁

private theorem mul (h : SplitFlow q t F) (k : SplitFlow q t H) :
    SplitFlow q t (fun p => F p * H p) := by
  obtain ⟨d,h₁,h₂⟩ := h
  obtain ⟨e,k₁,k₂⟩ := k
  refine ⟨fun i => d i * H (flow a q t) + F (flow a q t) * e i, ?_, ?_⟩
  · rw [sum_add_distrib,← sum_mul,← mul_sum]
    exact h₁.mul k₁
  · intro i
    have hh := (h₂ i).mul (k₂ i)
    rw [Axis.along_self] at hh
    exact hh

private theorem compG (h : SplitFlow q t F) : SplitFlow q t (fun p => G (F p)) := by
  obtain ⟨d,h₁,h₂⟩ := h
  refine ⟨fun i => G' (F (flow a q t)) * d i, ?_, ?_⟩
  · rw [← mul_sum]
    exact (G_deriv_all _).comp_hasDerivWithinAt t h₁
  · intro i
    simpa only [Axis.along_self,Function.comp_def] using
      (G_deriv_all _).comp_hasDerivWithinAt t (h₂ i)

private theorem sum {ι : Type} [Fintype ι] {L : ι → Law a → ℝ}
    (h : ∀ j, SplitFlow q t (L j)) : SplitFlow q t (fun p => ∑ j, L j p) := by
  choose d hd he using h
  refine ⟨fun i => ∑ j, d j i, ?_, ?_⟩
  · rw [sum_comm]
    exact HasDerivWithinAt.fun_sum (fun j _ => hd j)
  · intro i
    exact HasDerivWithinAt.fun_sum (fun j _ => he j i)

private theorem left (r : Law b) (h : SplitFlow q t F) :
    SplitFlow (a := a ⊗ᶜ b) (q,r) t (fun p => F p.1) := by
  obtain ⟨d,h₁,h₂⟩ := h
  refine ⟨Sum.elim d (fun _ => 0), ?_, ?_⟩
  · have hh : (∑ i : Axis a ⊕ Axis b, Sum.elim d (fun _ => 0) i) = ∑ i, d i := by
      simp [Fintype.sum_sum_type]
    rw [hh]
    exact h₁
  · rintro (i|i)
    · exact h₂ i
    · exact hasDerivWithinAt_const (x := t) (s := Iio t) (c := F (flow a q t))

private theorem right (r : Law b) (h : SplitFlow q t F) :
    SplitFlow (a := b ⊗ᶜ a) (r,q) t (fun p => F p.2) := by
  obtain ⟨d,h₁,h₂⟩ := h
  refine ⟨Sum.elim (fun _ => 0) d, ?_, ?_⟩
  · have hh : (∑ i : Axis b ⊕ Axis a, Sum.elim (fun _ => 0) d i) = ∑ i, d i := by
      simp [Fintype.sum_sum_type]
    rw [hh]
    exact h₁
  · rintro (i|i)
    · exact hasDerivWithinAt_const (x := t) (s := Iio t) (c := F (flow a q t))
    · exact h₂ i

private theorem bias {p : Bias} (hp : OpenLaw bit p) (ht : t ∈ interiorTime) :
    SplitFlow (a := bit) p t (fun z => z.val) := by
  obtain ⟨w, hw⟩ := bit_rates p hp ht
  refine ⟨fun _ => w.β/2, ?_, fun _ => hw⟩
  have he : (∑ _ : Axis bit, w.β/2) = w.β/2 := by
    change (∑ _ : Unit, w.β/2) = _
    simp
  rw [he]
  exact hw

private theorem kernel_fun (hq : OpenLaw a q) (ht : t ∈ interiorTime) (s x : a.X) :
    SplitFlow q t (fun p => kernel a p s x) := by
  induction a with
  | unit => exact const 1
  | bit =>
    have h := bias hq ht
    cases s <;> cases x
    · exact (const 1).sub h
    · exact h
    · exact const (-1/2)
    · exact const (1/2)
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    obtain ⟨s,u⟩ := s
    obtain ⟨x,y⟩ := x
    exact ((ha hq.1 s x).left r).mul ((hb hq.2 u y).right q)

private theorem variance_fun (hq : OpenLaw a q) (ht : t ∈ interiorTime) (s : a.X) :
    SplitFlow q t (fun p => ν a p s) := by
  induction a with
  | unit => exact const 1
  | bit =>
    have h := bias hq ht
    cases s
    · exact const 1
    · exact ((const 4).mul h).mul ((const 1).sub h)
  | pair a b ha hb =>
    obtain ⟨q,r⟩ := q
    obtain ⟨s,u⟩ := s
    exact ((ha hq.1 s).left r).mul ((hb hq.2 u).right q)

private theorem coeff (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (s : a.X) :
    SplitFlow q t (fun p => U p f s) :=
  sum (L := fun x p => f x * kernel a p s x) (fun x => (const _).mul (kernel_fun hq ht s x))

private theorem mass (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (s : a.X) :
    SplitFlow q t (fun p => P p f s) := by
  have h := coeff hq ht f s
  simp only [P,sq]
  exact (variance_fun hq ht s).mul (h.mul h)

private theorem entropy_atom (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (s : a.X) :
    SplitFlow q t (fun p => atom p f s) := by
  by_cases hs : s = a.nil
  · simp only [atom,hs,ite_true]
    exact const 0
  simp only [atom,ite_eq_right hs,← zero_sub]
  exact ((const 0).sub (variance_fun hq ht s)).mul (coeff hq ht (sign f) s).compG

private theorem variance (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) :
    SplitFlow q t (fun p => V p f) :=
  (const 1).sub (mass hq ht (sign f) a.nil)

end SplitFlow

theorem nats_deriv_sum (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (d : Axis a → ℝ)
    (hd : ∀ i : Axis a, HasDerivWithinAt (fun s => nats (i.along q t s) f) (d i) (Iio t) t) :
    HasDerivWithinAt (fun s => nats (flow a q s) f) (∑ i, d i) (Iio t) t := by
  apply SplitFlow.total (F := fun p => nats p f) _ d hd
  simp only [nats_sum]
  exact SplitFlow.sum (L := fun s p => atom p f s) (SplitFlow.entropy_atom hq ht f)

theorem Delta_deriv_sum (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (d : Axis a → ℝ)
    (hd : ∀ i : Axis a, HasDerivWithinAt (fun s => Delta (i.along q t s) f) (d i) (Iio t) t) :
    HasDerivWithinAt (fun s => Delta (flow a q s) f) (∑ i, d i) (Iio t) t := by
  apply SplitFlow.total (F := fun p => Delta p f) _ d hd
  apply SplitFlow.sub _ (SplitFlow.variance hq ht f)
  exact SplitFlow.sum (L := fun s p => a.size s * P p (sign f) s)
    (fun s => (SplitFlow.const _).mul (SplitFlow.mass hq ht _ s))

theorem V_deriv_sum (hq : OpenLaw a q) (ht : t ∈ interiorTime) (f : Fn a) (d : Axis a → ℝ)
    (hd : ∀ i : Axis a, HasDerivWithinAt (fun s => V (i.along q t s) f) (d i) (Iio t) t) :
    HasDerivWithinAt (fun s => V (flow a q s) f) (∑ i, d i) (Iio t) t :=
  (SplitFlow.variance hq ht f).total d hd

end FEI
