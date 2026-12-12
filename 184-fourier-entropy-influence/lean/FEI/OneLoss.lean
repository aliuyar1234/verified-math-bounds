module

public import FEI.AxisCost
public import FEI.PairLoss

/-! The three generator inequalities of (F3) for a single moving input.
The other input probabilities stay fixed, including in the two restrictions. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real Set
open scoped Classical
variable {a : Cube}

namespace OneLoss

variable {q : Bias} {t : ℝ} (w : BitRates (bitFlow q t) t)
  (hd : HasDerivWithinAt (fun z => (bitFlow q z).val) (w.β/2) (Iio t) t)

include hd in
private theorem dVar :
    HasDerivWithinAt (fun z => bitVar (bitFlow q z))
      (-2*(2*(bitFlow q t).val-1)*w.β) (Iio t) t := by
  convert (hd.const_mul 4).mul (hd.const_sub 1) using 1
  · rfl
  ring

include hd in
private theorem linear_loss (f : Bias → ℝ) (l r c : ℝ)
    (h : ∀ x : Bias, f x = (1-x.val)*l + x.val*r + bitVar x*c) :
    ∃ d : ℝ, HasDerivWithinAt (fun z => f (bitFlow q z)) d (Iio t) t ∧
      d + w.lo*(f (bitFlow q t) - l) + w.hi*(f (bitFlow q t) - r) =
        bitVar (bitFlow q t)*c := by
  simp_rw [h]
  refine ⟨_, (((hd.const_sub 1).mul_const l).add (hd.mul_const r)).add
    ((dVar w hd).mul_const c), ?_⟩
  linarith only [congrArg (fun z => z*c) w.total, congrArg (fun z => z*(r-l)) w.first]

private theorem var_formula (p : Law a) (u v : Fn a) (x : Bias) :
    V (x,p) (mux u v) = (1-x.val)*V p u + x.val*V p v +
      bitVar x * (mean p v - mean p u)^2 := mux_V x p u v

private theorem delta_formula (p : Law a) (u v : Fn a) (x : Bias) :
    Delta (x,p) (mux u v) = (1-x.val)*Delta p u + x.val*Delta p v +
      bitVar x * (pivotMass p u v - (mean p v - mean p u)^2) := by
  rw [← J,← pivotal_deficit]
  ring

private theorem signed_mux (u v : Fn a) : sign (mux u v) = mux (sign u) (sign v) := by
  funext ⟨z,x⟩
  cases z <;> rfl

private def bin (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :=
  atom (x,p) (mux u v) (false,s) + atom (x,p) (mux u v) (true,s)

private theorem bin_sum (x : Bias) (p : Law a) (u v : Fn a) :
    nats (x,p) (mux u v) = ∑ s, bin x p u v s := by
  rw [nats_sum,sum_pair,sum_bit,← sum_add_distrib]
  rfl

private theorem bin_nil (p : Law a) (u v : Fn a) (x : Bias) :
    bin x p u v a.nil = (1-x.val)*0 + x.val*0 + bitVar x * (-G (mean p v - mean p u)) := by
  have he : (U p (sign v) a.nil - U p (sign u) a.nil)/2 = mean p v - mean p u := by
    rw [U_sign,U_sign,mean,mean]
    ring
  simp [bin,atom,nil,signed_mux,(mux_U x p (sign u) (sign v) a.nil).2,he,ν,bitVar]

private def blend (x : Bias) (l r : ℝ) := (1-x.val)*l + x.val*r

private theorem bin_nonempty (p : Law a) (u v : Fn a) {s : a.X} (hs : s ≠ a.nil) (x : Bias) :
    bin x p u v s = ν a p s *
      (-G (blend x (U p (sign u) s) (U p (sign v) s)) -
        bitVar x * G ((U p (sign v) s-U p (sign u) s)/2)) := by
  simp only [bin,atom,nil,Prod.mk.injEq,hs,and_false,ite_false,signed_mux,
    (mux_U x p (sign u) (sign v) s).1,(mux_U x p (sign u) (sign v) s).2,
    ν,bitVar,blend,Bool.false_eq_true,ite_true]
  ring

include hd in
private theorem dBlend (l r : ℝ) :
    HasDerivWithinAt (fun z => blend (bitFlow q z) l r)
      (w.β*((r-l)/2)) (Iio t) t := by
  convert ((hd.const_sub 1).mul_const l).add (hd.mul_const r) using 1
  · rfl
  ring

private theorem level_sum (x : Bias) (p : Law a) (u v : Fn a) :
    J x p u v = ∑ s, if s = a.nil then 0 else bitVar x * P p (diff u v) s := by
  have hz : (∑ s, changeZero (P p (diff u v)) 0 s) =
      pivotMass p u v - (mean p v - mean p u)^2 := by
    simpa only [id_eq,parseval_product,P_diff_nil,pivotMass,zero_add,zero_sub,sub_eq_add_neg]
      using sum_change (P p (diff u v)) 0 id
  rw [J,← hz,mul_sum]
  simp [changeZero,mul_ite]

private theorem scaled_loss {x : Bias} (w : BitRates x t) (ht : t ∈ interiorTime)
    (l r m : ℝ) (hm : 0 ≤ m) :
    let X := blend x l r
    let Y := (r-l)/2
    m * (-(G' X * (w.β*Y)) - (-2*(2*x.val-1)*w.β)*G Y) +
      w.lo*(m*(-G X - bitVar x*G Y) - -m*G l) +
      w.hi*(m*(-G X - bitVar x*G Y) - -m*G r) ≤
      ent (m * X^2) + ent (m * (bitVar x * Y^2)) -
        ent (m * X^2 + m * (bitVar x * Y^2)) +
        m * (bitVar x * Y^2) * log (bitVar x) + drift t * (bitVar x * (m * Y^2)) := by
  intro X Y
  have H := pair_loss w ht X Y
  have h₀ : X+(-2*x.val)*Y = l := by unfold X Y blend; ring
  have h₁ : X+(2-2*x.val)*Y = r := by unfold X Y blend; ring
  rw [h₀,h₁] at H
  rw [← mul_add,ent_mul,ent_mul m,ent_mul m]
  linarith only [mul_le_mul_of_nonneg_left H hm,congrArg (fun z => z*(m*G Y)) w.total]

private def binCost (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :=
  if s = a.nil then -bitVar x * G (mean p v - mean p u)
    else ent (P (x,p) (sign (mux u v)) (false,s)) +
      ent (P (x,p) (sign (mux u v)) (true,s)) -
      ent (P (x,p) (sign (mux u v)) (false,s) + P (x,p) (sign (mux u v)) (true,s)) +
      P (x,p) (sign (mux u v)) (true,s) * log (bitVar x)

private theorem pcells (x : Bias) (p : Law a) (u v : Fn a) (s : a.X) :
    P (x,p) (sign (mux u v)) (false,s) =
      ν a p s * (blend x (U p (sign u) s) (U p (sign v) s))^2 ∧
    P (x,p) (sign (mux u v)) (true,s) =
      ν a p s * (bitVar x * ((U p (sign v) s-U p (sign u) s)/2)^2) := by
  simp only [P,signed_mux,(mux_U x p (sign u) (sign v) s).1,
    (mux_U x p (sign u) (sign v) s).2,ν,bitVar,blend,Bool.false_eq_true,ite_true,ite_false]
  constructor <;> ring

include hd in
private theorem bin_loss (ht : t ∈ interiorTime) (p : Law a) (u v : Fn a) (s : a.X) :
    ∃ d : ℝ, HasDerivWithinAt (fun z => bin (bitFlow q z) p u v s) d (Iio t) t ∧
      d + w.lo*(bin (bitFlow q t) p u v s - atom p u s) +
        w.hi*(bin (bitFlow q t) p u v s - atom p v s) ≤
      binCost (bitFlow q t) p u v s +
        drift t * (if s = a.nil then 0 else bitVar (bitFlow q t) * P p (diff u v) s) := by
  by_cases hs : s = a.nil
  · subst s
    obtain ⟨d,h₁,h₂⟩ := linear_loss w hd (fun x => bin x p u v a.nil) 0 0
      (-G (mean p v - mean p u)) (bin_nil p u v)
    refine ⟨d,h₁,?_⟩
    simpa [atom,binCost] using h₂.le
  let l := U p (sign u) s
  let r := U p (sign v) s
  let Y := (r-l)/2
  have dX := (G_deriv_all _).comp_hasDerivWithinAt t (dBlend w hd l r)
  have dY := (dVar w hd).mul_const (G Y)
  simp_rw [bin_nonempty p u v hs]
  refine ⟨_,(dX.neg.sub dY).const_mul (ν a p s),?_⟩
  rw [binCost,ite_eq_right hs,ite_eq_right hs,(pcells _ p u v s).1,(pcells _ p u v s).2]
  simp only [atom,ite_eq_right hs,P,diff_U]
  exact scaled_loss w ht l r _ (ν_nn p s)

include hd in
private theorem entropy_loss (ht : t ∈ interiorTime) (p : Law a) (u v : Fn a) :
    ∃ d : ℝ, HasDerivWithinAt (fun z => nats (bitFlow q z,p) (mux u v)) d (Iio t) t ∧
      d + w.lo*(nats (bitFlow q t,p) (mux u v) - nats p u) +
        w.hi*(nats (bitFlow q t,p) (mux u v) - nats p v) ≤
      coordCost (bitFlow q t) p u v + drift t * J (bitFlow q t) p u v := by
  choose d H E using bin_loss w hd ht p u v
  simp_rw [bin_sum]
  refine ⟨∑ s, d s,HasDerivWithinAt.fun_sum (A := fun s z => bin (bitFlow q z) p u v s)
    (fun s _ => H s),?_⟩
  rw [nats_sum,nats_sum,level_sum,coordCost,← sum_sub_distrib,← sum_sub_distrib,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum (fun s _ => E s)

end OneLoss
open OneLoss

set_option maxHeartbeats 800000 in
theorem one_loss (q : Bias) (p : Law a) (u v : Fn a) {t : ℝ} (ht : t ∈ interiorTime)
    (w : BitRates (bitFlow q t) t)
    (hd : HasDerivWithinAt (fun z => (bitFlow q z).val) (w.β/2) (Iio t) t) :
    ∃ dF dD dV : ℝ,
      HasDerivWithinAt (fun z => nats (bitFlow q z,p) (mux u v)) dF (Iio t) t ∧
      HasDerivWithinAt (fun z => Delta (bitFlow q z,p) (mux u v)) dD (Iio t) t ∧
      HasDerivWithinAt (fun z => V (bitFlow q z,p) (mux u v)) dV (Iio t) t ∧
      dF + w.lo*(nats (bitFlow q t,p) (mux u v) - nats p u) +
        w.hi*(nats (bitFlow q t,p) (mux u v) - nats p v) ≤
        coordCost (bitFlow q t) p u v + drift t * J (bitFlow q t) p u v ∧
      dD + w.lo*(Delta (bitFlow q t,p) (mux u v) - Delta p u) +
        w.hi*(Delta (bitFlow q t,p) (mux u v) - Delta p v) = J (bitFlow q t) p u v ∧
      dV + w.lo*(V (bitFlow q t,p) (mux u v) - V p u) +
        w.hi*(V (bitFlow q t,p) (mux u v) - V p v) =
        bitVar (bitFlow q t) * (mean p v - mean p u)^2 := by
  obtain ⟨dF,hF,eF⟩ := entropy_loss w hd ht p u v
  obtain ⟨dD,hD,eD⟩ := linear_loss w hd (fun x => Delta (x,p) (mux u v))
    (Delta p u) (Delta p v) (pivotMass p u v - (mean p v - mean p u)^2) (delta_formula p u v)
  obtain ⟨dV,hV,eV⟩ := linear_loss w hd (fun x => V (x,p) (mux u v))
    (V p u) (V p v) ((mean p v - mean p u)^2) (var_formula p u v)
  exact ⟨dF,dD,dV,hF,hD,hV,eF,eD,eV⟩

end FEI
