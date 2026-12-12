module

public import FEI.Gaps

/-! Reveal the input from last to first. This section separates the
one-slice inequality (R10) from its Fourier and entropy telescopes. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

def appendBit (u v : Fn a) := flip (mux u v)
def diff (u v : Fn a) : Fn a := fun x => v x - u x

theorem append_boolean {u v : Fn a} (hu : Boolean u) (hv : Boolean v) :
    Boolean (appendBit u v) := by
  rintro ⟨x,z⟩
  cases z
  · exact hu x
  · exact hv x

theorem append_hat (u v : Fn a) (s : a.X) (z : bit.X) :
    hat (appendBit u v) (s,z) = hat (mux u v) (z,s) := by
  rw [← U_fair,← U_fair,fair,fair]
  exact U_flip (fair bit) (fair a) _ _ _

theorem append_avg (u v : Fn a) : avg (appendBit u v) = (avg u + avg v)/2 := by
  rw [← hat_nil,nil,append_hat,show bit.nil = false from rfl,(hat_mux _ _ _).1,hat_nil,hat_nil]

theorem append_V (u v : Fn a) :
    V (fair (a ⊗ᶜ bit)) (appendBit u v) =
    (V (fair a) u + V (fair a) v)/2 + (avg v - avg u)^2 := by
  rw [V_eq,V_eq,V_eq,mean_fair,mean_fair,mean_fair,append_avg]
  ring

theorem append_I (u v : Fn a) :
    I (appendBit u v) = (I u + I v)/2 + avg (c := a) (fun x => diff u v x ^ 2) := by
  have he : I (appendBit u v) = I (mux u v) := by
    rw [I_eq,I_eq,deg,deg,sum_pair,sum_pair (a := bit) (b := a),sum_comm]
    congr 1
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro s _
    rw [power,power,append_hat,size,size,add_comm]
    rfl
  rw [he,I_mux]
  rfl

def gapTotal (f : Fn a) := ∑ s, 4 * power f s * gapLength a 0 s

def localGap (u v : Fn a) :=
  ∑ s, power (diff u v) s * -log (qGap (skipCount a 0 s))

theorem append_gap (u v : Fn a) : gapTotal (appendBit u v) =
    (gapTotal u + gapTotal v)/2 + localGap u v := by
  unfold gapTotal localGap
  rw [sum_pair,← sum_add_distrib,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have hd : hat (diff u v) s = hat v s - hat u s := by
    simp only [hat,diff,sub_mul,avg_sub]
  rw [sum_bit]
  simp only [power,hd,gapLength]
  rw [append_hat u v s false,append_hat u v s true,(hat_mux u v s).1,(hat_mux u v s).2]
  norm_num
  ring

theorem gap_spectrum (f : Fn a) : ∑ s, nonemptyLaw f s * gapLength a 0 s = gapTotal f := by
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil
  · have hh (c : Cube) (d : ℕ) : gapLength c d c.nil = 0 := by
      induction c generalizing d with
      | unit => rfl
      | bit => rfl
      | pair l r hl hr => simp [gapLength,nil,hl,hr]
    simp [hs,hh]
  rw [nonemptyLaw,changeZero,ite_eq_right hs,P_sign _ _ s hs,P_fair]

/-- Local logarithmic inequality, before dividing by the pivotal mass. -/
def SliceEstimate (u v : Fn a) :=
  4 * ent ((avg u + avg v)/2) - 2*ent (avg u) - 2*ent (avg v) +
    log 3 * (avg v - avg u)^2 + localGap u v ≤
    log 24 * avg (c := a) (fun x => diff u v x ^ 2)

def revealBudget (f : Fn a) :=
  4 * ent (avg f) + log 3 * V (fair a) f + gapTotal f ≤ log 24 * I f

theorem reveal_step {u v : Fn a} (hu : revealBudget u) (hv : revealBudget v)
    (he : SliceEstimate u v) : revealBudget (appendBit u v) := by
  rw [revealBudget,append_avg,append_gap,append_V,append_I]
  unfold revealBudget at hu hv
  unfold SliceEstimate at he
  linarith only [hu,hv,he]

/-- Each constructor removes the weakest remaining bit in the given order.
The two premises are its two restrictions at the current suffix. -/
inductive Reveals : ∀ {a : Cube}, Fn a → Prop
  | start (x : ℝ) (hx : x = 0 ∨ x = 1) : Reveals (a := unit) (fun _ => x)
  | step {a : Cube} {u v : Fn a} : Reveals u → Reveals v →
      SliceEstimate u v → Reveals (appendBit u v)

theorem Reveals.budget {f : Fn a} (hr : Reveals f) : Boolean f ∧ revealBudget f := by
  induction hr with
  | start x hx =>
    refine ⟨fun _ => hx,?_⟩
    rw [revealBudget,V_eq,mean_fair,avg_const,gapTotal,sum_unit,I,deg,sum_unit]
    rcases hx with rfl|rfl <;> simp [size,gapLength,ent]
  | step _ _ h ih ig => exact ⟨append_boolean ih.1 ig.1,reveal_step ih.2 ig.2 h⟩

theorem profile_of_slices {f : Fn a} (hr : Reveals f) (h : avg f ≤ 1/2) :
    GapProfile f := by
  apply profile_from_code hr.budget.1 (gap_kraft a)
  rw [GapCost,gap_spectrum,rare,min_eq_left (by linarith : avg f ≤ 1-avg f)]
  exact hr.budget.2

end FEI
