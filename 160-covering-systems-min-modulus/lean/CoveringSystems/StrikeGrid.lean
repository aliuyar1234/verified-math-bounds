import CoveringSystems.HeightHinge
import CoveringSystems.StatsStep

namespace CoveringSystems.StrikeGrid
open DivisorModel PrimeStage

abbrev scale : Nat := 2^54
abbrev width : Nat := 501

def ceilQuot (n d : Nat) := (n+d-1)/d

theorem roundUp {x : Rat} {n d : Nat} (hd : 0 < d) (h : x*(d : Rat) ≤ (n : Rat)) :
    x ≤ (ceilQuot n d : Rat) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hd)
  have hc := Rat.natCast_le_natCast.mpr (R4.ceil_mul n d hd)
  rw [Rat.natCast_mul] at hc
  exact Rat.le_trans h hc

structure Row where
  mean : Nat
  cells : Nat
  cost : Nat
  deriving DecidableEq

def initial : Row := ⟨scale,scale,0⟩

def get (r : Row) (i : Nat) := (r.cells >>> (64*i)) % 2^64

def interp (r : Row) (d t : Nat) : Nat :=
  let q := t/d
  let m := t%d
  (d-m)*get r q + m*get r (q+1)

def terms (p : Nat) := if p≤3 then 60 else if p≤11 then 28 else if p≤31 then 18 else if p≤97 then 13 else 10

def positive (r : Row) (p t i : Nat) : Nat → Nat
  | 0 => ceilQuot (r.mean*((i+2)*(p-1)+1)) (p-1)
  | k+1 => ceilQuot ((p-1)*interp r (i+2) t + positive r p t (i+1) k) p

def cell (r : Row) (p a t : Nat) : Nat :=
  let q := p*(10000-a)
  ceilQuot ((q-10000)*get r t + 10000*positive r p t 0 (terms p)) q

def price (r : Row) (p a : Nat) := ceilQuot (interp r 10000 (a*(p-1))) ((10000-a)*(p-1))

def nextMean (r : Row) (p a : Nat) : Nat :=
  let den := (10000-a)*(p-1)
  ceilQuot (r.mean*(den+10000)) den

def nextCost (r : Row) (p a : Nat) : Nat :=
  if 29 ≤ p then r.cost+price r p a else r.cost

def Checks (r s : Row) (p a : Nat) : Prop :=
  nextMean r p a ≤ s.mean ∧ nextCost r p a ≤ s.cost ∧
  ∀ t, t < width → cell r p a t ≤ get s t

def Valid (pre : List PrimeStage) (r : Row) : Prop :=
  (pre.map firstFactor).prod*(scale : Rat) ≤ (r.mean : Rat) ∧
  ∀ t, t < width → heightHinge pre 1 (t : Rat)*scale ≤ (get r t : Rat)

theorem initial_valid : Valid [] initial := by
  constructor
  · simp [initial,Rat.one_mul]
  · intro t ht
    simp only [heightHinge,expectation,List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul]
    by_cases h : t=0
    · subst t; decide +kernel
    · have hp : (1 : Rat) ≤ (t : Rat) := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ t)
      have hz : max 0 (1-(t : Rat))=0 := by grind
      rw [hz,Rat.zero_mul]; exact Rat.natCast_nonneg

theorem interp_bound {pre : List PrimeStage} {r : Row} (v : Valid pre r)
    {d t : Nat} (hd : 0 < d) (ht : t/d+1 < width) :
    heightHinge pre (d : Rat) (t : Rat)*scale ≤ (interp r d t : Rat) := by
  let q := t/d
  let m := t%d
  let l := d-m
  have hm : m ≤ d := Nat.le_of_lt (Nat.mod_lt _ hd)
  have hsum : l+m=d := Nat.sub_add_cancel hm
  have hw : l*q+m*(q+1)=t := by
    calc
      _ = (l+m)*q+m := by grind only
      _ = _ := by rw [hsum,Nat.add_comm]; exact Nat.mod_add_div ..
  have H := heightHinge_chord pre (Rat.natCast_nonneg (a := l)) (Rat.natCast_nonneg (a := m))
    (by simpa using congrArg (fun n : Nat => (n : Rat)) hsum)
    (by simpa only [Rat.natCast_add,Rat.natCast_mul] using congrArg (fun n : Nat => (n : Rat)) hw)
  have H1 := Rat.mul_le_mul_of_nonneg_right (v.2 q (by dsimp [q]; omega)) (Rat.natCast_nonneg (a := l))
  have H2 := Rat.mul_le_mul_of_nonneg_right (v.2 (q+1) ht) (Rat.natCast_nonneg (a := m))
  have H3 := Rat.mul_le_mul_of_nonneg_right H (Rat.natCast_nonneg (a := scale))
  change _ ≤ ((l*get r q + m*get r (q+1) : Nat) : Rat)
  simp only [Rat.natCast_mul,Rat.natCast_add] at H2 H3 ⊢
  grind only

private theorem primeIdent (b : PrimeStage) :
    (b.prime : Rat)*b.u=1 ∧ ((b.prime-1 : Nat) : Rat)*inverseGap b=1 ∧
      ((b.prime-1 : Nat) : Rat)+1=(b.prime : Rat) := by
  have h := b.oneLt
  have hc := congrArg (fun n : Nat => (n : Rat)) (show b.prime-1+1=b.prime by omega)
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at hc
  refine ⟨Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))),?_,hc⟩
  have he : ((b.prime-1 : Nat) : Rat)=(b.prime : Rat)-1 := by grind only
  rw [he,inverseGap]; exact Rat.mul_inv_cancel _ (by have := Rat.natCast_lt_natCast.mpr h; grind)

private theorem prod_concat (xs ys : List Rat) : (xs++ys).prod=xs.prod*ys.prod := by
  induction xs with
  | nil => simp [Rat.one_mul]
  | cons x xs ih => simp only [List.cons_append,List.prod_cons,ih,Rat.mul_assoc]

private theorem weighted_coeff {s x y X Y q l w : Rat}
    (coef : q*w=10000) (split : l+10000=q) (pos : 0 ≤ q)
    (bound : (1-w)*(x*s)+w*(y*s) ≤ (1-w)*X+w*Y) :
    ((1-w)*x+w*y)*s*q ≤ l*X+10000*Y := by
  have B := Rat.mul_le_mul_of_nonneg_right bound pos
  calc
    _ = ((1-w)*(x*s)+w*(y*s))*q := by grind only
    _ ≤ _ := B
    _ = (q-q*w)*X+(q*w)*Y := by grind only
    _ = _ := by rw [coef]; grind only

private theorem positive_bound (r : Row) (b : PrimeStage) (t i k : Nat) :
    geometricRow b.u (inverseGap b) (fun e => (interp r (e+1) t : Rat)) r.mean i k ≤
      (positive r b.prime t i k : Rat) := by
  obtain ⟨hu,hg,hp⟩ := primeIdent b
  have hh := b.oneLt
  induction k generalizing i with
  | zero =>
    apply roundUp (by omega : 0 < b.prime-1)
    simp only [geometricRow,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    calc
      _ = (r.mean : Rat)*(((i : Rat)+2)*((b.prime-1 : Nat) : Rat)+((b.prime-1 : Nat) : Rat)*inverseGap b) := by grind only
      _ ≤ _ := by rw [hg]; exact Rat.le_refl
  | succ k ih =>
    apply roundUp (by omega : 0 < b.prime)
    have h := ih (i+1)
    simp only [geometricRow,Rat.natCast_mul,Rat.natCast_add]
    have eq (x y : Rat) :
        ((1-b.u)*x+b.u*y)*(b.prime : Rat) = ((b.prime-1 : Nat) : Rat)*x+y := by grind only
    rw [eq]
    grind only

private theorem factorIdent (b : PrimeStage) {a : Nat} (ha : a ≤ 5000) (hs : b.δ=(a : Rat)/10000) :
    ((10000-a : Nat) : Rat)*Fibre.cap b.δ=10000 ∧
    ((b.prime*(10000-a) : Nat) : Rat)*(Fibre.cap b.δ*b.u)=10000 := by
  have hsum := congrArg (fun n : Nat => (n : Rat)) (show 10000-a+a=10000 by omega)
  rw [Rat.natCast_add] at hsum
  have hc := Fibre.cap_cancel b.delta_lt
  have H : ((10000-a : Nat) : Rat)*Fibre.cap b.δ=10000 := by rw [hs] at hc ⊢; grind only
  refine ⟨H,?_⟩
  rw [Rat.natCast_mul]
  have hu := (primeIdent b).1
  calc
    _ = (((10000-a : Nat) : Rat)*Fibre.cap b.δ)*((b.prime : Rat)*b.u) := by grind only
    _ = _ := by rw [H,hu,Rat.mul_one]

theorem step_valid (pre : List PrimeStage) (r s : Row) (v : Valid pre r)
    (b : PrimeStage) {a : Nat} (ha : a ≤ 5000) (hs : b.δ = (a : Rat)/10000)
    (depth : terms b.prime ≤ b.depth) (step : Checks r s b.prime a) : Valid (pre++[b]) s := by
  obtain ⟨hu,hg,hp⟩ := primeIdent b
  obtain ⟨hc,hf⟩ := factorIdent b ha hs
  have hpos := b.oneLt
  let den := (10000-a)*(b.prime-1)
  have hd : 0 < den := Nat.mul_pos (by omega) (by omega)
  constructor
  · refine Rat.le_trans ?_ (Rat.natCast_le_natCast.mpr step.1)
    change _ ≤ (ceilQuot (r.mean*(den+10000)) den : Rat)
    apply roundUp hd
    have H := Rat.mul_le_mul_of_nonneg_right v.1 (Rat.natCast_nonneg (a := den+10000))
    have F : firstFactor b*(den : Rat) = (den : Rat)+10000 := by
      unfold firstFactor den; rw [Rat.natCast_mul]
      calc
        _ = ((10000-a : Nat) : Rat)*((b.prime-1 : Nat) : Rat)+
          (((10000-a : Nat) : Rat)*Fibre.cap b.δ)*(((b.prime-1 : Nat) : Rat)*inverseGap b) := by grind only
        _ = _ := by rw [hc,hg,Rat.mul_one]
    rw [List.map_append,prod_concat]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
    change (pre.map firstFactor).prod*firstFactor b*(scale : Rat)*(den : Rat) ≤ ((r.mean*(den+10000) : Nat) : Rat)
    calc
      _ = (pre.map firstFactor).prod*(scale : Rat)*(firstFactor b*(den : Rat)) := by grind only
      _ ≤ _ := by rw [F]; simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using H
  · intro t ht
    refine Rat.le_trans ?_ (Rat.natCast_le_natCast.mpr (step.2.2 t ht))
    let q := b.prime*(10000-a)
    have hq : 10000 ≤ q := by
      have := Nat.mul_le_mul (show 2 ≤ b.prime from b.oneLt) (show 5000 ≤ 10000-a by omega)
      dsimp [q]; omega
    have hqsub := congrArg (fun n : Nat => (n : Rat)) (show q-10000+10000=q by omega)
    rw [Rat.natCast_add] at hqsub
    apply roundUp (by omega : 0 < q)
    let f := fun e : Nat => heightHinge pre ((e : Rat)+1) (t : Rat)*(scale : Rat)
    have lin (e : Nat) : f e ≤ (r.mean : Rat)*((e : Rat)+1) := by
      have h0 : 0 ≤ (e : Rat)+1 := by have := Rat.natCast_nonneg (a := e); grind only
      have h1 := Rat.mul_le_mul_of_nonneg_right (heightHinge_linear pre h0 (Rat.natCast_nonneg (a := t))) (Rat.natCast_nonneg (a := scale))
      have h2 := Rat.mul_le_mul_of_nonneg_left v.1 h0
      unfold f; grind only
    have points (e : Nat) (he : 0 < e) (_ : e ≤ terms b.prime) :
        f e ≤ (interp r (e+1) t : Rat) := by
      have hsmall := Nat.div_le_div_left (a := t) (show 2 ≤ e+1 by omega) (by decide : 0 < 2)
      have := interp_bound v (show 0 < e+1 by omega) (t := t) (by unfold width at ht ⊢; omega)
      simpa only [f,Rat.natCast_add,Rat.natCast_ofNat] using this
    have bound := geometricRow_bound b f (fun e => (interp r (e+1) t : Rat))
      (Rat.natCast_nonneg (a := r.mean)) lin 0 (terms b.prime) b.depth depth (by simpa using points)
    have H := Rat.le_trans (by simpa only [Nat.zero_add] using bound) (positive_bound r b t 0 (terms b.prime))
    have H0 := v.2 t ht
    have ker := Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) b.cap_bound H0 H
    rw [heightHinge_step,Exponent.law_mean]
    simp only [Rat.one_mul,Rat.natCast_ofNat,Rat.zero_add]
    unfold f Bellman.kernel at ker
    rw [mass_mul_right] at ker
    change (q : Rat)*(Fibre.cap b.δ*b.u)=10000 at hf
    change _ ≤ (((q-10000)*get r t+10000*positive r b.prime t 0 (terms b.prime) : Nat) : Rat)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    exact weighted_coeff hf hqsub Rat.natCast_nonneg ker

end CoveringSystems.StrikeGrid
