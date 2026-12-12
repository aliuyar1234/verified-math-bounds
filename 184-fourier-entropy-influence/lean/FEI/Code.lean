module

public import FEI.FairProfile

/-! Mask coding, Gibbs' inequality and the length tangent, §3.5–3.6.
All the costs below are in nats. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a : Cube}

def nonemptyLaw (f : Fn a) := changeZero (P (fair a) (sign f)) 0

theorem nonempty_nn (f : Fn a) (s : a.X) : 0 ≤ nonemptyLaw f s := by
  unfold nonemptyLaw changeZero
  split
  · exact le_rfl
  · exact P_nn _ _ _

theorem nonempty_deg (f : Fn a) : deg (nonemptyLaw f) = I f := by
  rw [← D_fair,D]
  unfold deg
  apply sum_congr rfl
  intro s _
  by_cases hs : s = a.nil <;> simp [hs,nonemptyLaw,changeZero]

theorem ν_fair (s : a.X) : ν a (fair a) s = 1 := by
  induction a with
  | unit => rfl
  | bit => cases s <;> norm_num [ν,fair]
  | pair a b ha hb => obtain ⟨s,t⟩ := s; simp [ν,fair,ha,hb]

theorem fair_entropy (f : Fn a) : nats (fair a) f = ∑ s, ent (nonemptyLaw f s) := by
  rw [nats,Hplus_refs]
  simp [refLog,ν_fair,nonemptyLaw]

private theorem gibbs_point {x m z : ℝ} (hx : 0 ≤ x) (hm : x ≤ m) :
    ent x ≤ -x*log m - x*z + (m*exp z - x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h] at hm ⊢
    simpa [ent] using mul_nonneg hm (exp_pos z).le
  have hp := h.trans_le hm
  have hl := log_le_sub_one_of_pos (show 0 < m * exp z / x by positivity)
  rw [log_div (by positivity) h.ne',log_mul hp.ne' (exp_pos _).ne',log_exp] at hl
  have he := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub x (m*exp z/x),mul_div_cancel₀ _ h.ne'] at he
  unfold ent
  linarith only [he]

def codeLog (l : Fn a) (v : ℝ) (s : a.X) :=
  log v + (a.size s - 1) * log (1-v) - l s

/-- Kraft inequality for positive mask lengths and their gap costs. -/
def Kraft (l : Fn a) :=
  ∀ v : ℝ, 0 < v → v < 1 →
    (∑ s, if s = a.nil then 0 else exp (codeLog l v s)) ≤ 1

theorem code_estimate {f l : Fn a} (hf : Boolean f) (hl : Kraft l)
    {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    nats (fair a) f ≤ ent (V (fair a) f) - V (fair a) f * log v -
      Delta (fair a) f * log (1-v) + ∑ s, nonemptyLaw f s * l s := by
  let p := nonemptyLaw f
  let m := V (fair a) f
  have hs : ∑ s, p s = m := zero_mass _ hf
  have hd : ∑ s, a.size s * p s = I f := nonempty_deg f
  have h₀ : 0 ≤ m := (V_bounds _ hf).1
  let r : Fn a := fun s => if s = a.nil then 0 else exp (codeLog l v s)
  have he (s : a.X) : ent (p s) ≤ -p s*log m - p s*log v -
      (a.size s * p s - p s) * log (1-v) + p s*l s + (m*r s - p s) := by
    by_cases h : s = a.nil
    · simp [p,r,h,nonemptyLaw,changeZero,ent]
    have hm : p s ≤ m := hs ▸ single_le_sum (f := p) (fun t _ => nonempty_nn f t) (mem_univ s)
    have hh := gibbs_point (z := codeLog l v s) (nonempty_nn f s) hm
    change ent (p s) ≤ -(p s) * log m - p s * codeLog l v s + (m * exp (codeLog l v s) - p s) at hh
    unfold r
    rw [ite_eq_right h]
    unfold codeLog at *
    linarith only [hh]
  have H := sum_le_sum (s := univ) (fun s _ => he s)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_neg_distrib,hs,hd] at H
  have hr : m * ∑ s, r s ≤ m := by simpa using mul_le_mul_of_nonneg_left (hl v hv hv') h₀
  rw [fair_entropy,Delta,D_fair,ent]
  change ∑ s, ent (p s) ≤ -m*log m-m*log v-(I f-m)*log (1-v)+∑ s, p s*l s
  linarith only [H,hr]

private theorem ent_small {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : ent (1-x) ≤ ent x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,ent]
  have hp : 0 < 1-x := by linarith
  have H := log_le_sub_one_of_pos (div_pos h hp)
  rw [log_div h.ne' hp.ne'] at H
  have he := mul_le_mul_of_nonneg_left H hp.le
  rw [mul_sub (1-x) (x/(1-x)),mul_div_cancel₀ _ hp.ne'] at he
  have H' := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at H'
  have hl := mul_le_mul_of_nonneg_left H' hp.le
  rw [mul_sub (1-x) (1-x)⁻¹,mul_inv_cancel₀ hp.ne'] at hl
  have hj := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-2*x by linarith)
  have hi := mul_le_mul_of_nonneg_left he h.le
  apply le_of_mul_le_mul_left _ hp
  unfold ent
  linarith only [hj,hi]

theorem variance_entropy {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    ent (4*x*(1-x)) ≤ 4 * ent x - log 4 * (4*x*(1-x)) := by
  rw [ent_mul,ent_mul,show ent 4 = -4 * log 4 from rfl]
  linarith only [mul_le_mul_of_nonneg_left (ent_small hx hu) hx]

def rare (f : Fn a) := min (avg f) (1-avg f)

theorem rare_variance (f : Fn a) : V (fair a) f = 4*rare f*(1-rare f) := by
  rw [V_eq,mean_fair,rare]
  rcases le_total (avg f) (1-avg f) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; ring

/-- Aggregated gap cost required of the pivotal slice argument. -/
def GapCost (f l : Fn a) :=
  4 * ent (rare f) + log 3 * V (fair a) f + (∑ s, nonemptyLaw f s * l s) ≤ log 24 * I f

theorem profile_from_code {f l : Fn a} (hf : Boolean f) (hl : Kraft l) (hg : GapCost f l) :
    GapProfile f := by
  have hp : 0 ≤ rare f := le_min hf.bounds.1 (sub_nonneg.mpr hf.bounds.2)
  have hq : rare f ≤ 1/2 := by
    unfold rare
    linarith [min_le_left (avg f) (1-avg f),min_le_right (avg f) (1-avg f)]
  have he := variance_entropy hp hq
  rw [← rare_variance] at he
  have hj : log 24 = log 2 + log 3 + log 4 := by
    rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  intro v hv hv'
  have H := code_estimate hf hl hv hv'
  rw [log_div (by norm_num) (sub_pos.mpr hv').ne',log_div (by norm_num) hv.ne',Delta,D_fair]
  rw [Delta,D_fair] at H
  unfold GapCost at hg
  rw [hj] at hg ⊢
  linarith only [H,hg,he]

end FEI
