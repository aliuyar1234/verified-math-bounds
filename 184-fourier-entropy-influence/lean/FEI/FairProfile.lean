module

public import FEI.Auxiliary
public import FEI.Chains

/-! Tangent forms of the fair entropy estimate (§3.6), and their use
in the two comparisons. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real
open scoped Classical
variable {a : Cube}

/-- The envelope after the gap estimate and before choosing a tangent. -/
def GapProfile (f : Fn a) :=
  ∀ v : ℝ, 0 < v → v < 1 → nats (fair a) f ≤
      log (24/(1-v)) * Delta (fair a) f + log (2/v) * V (fair a) f

theorem fair_empty_bound (f : Fn a) :
    H f * log 2 ≤ nats (fair a) f + V (fair a) f := by
  rw [H_split,nats,V,P_fair,power,hat_nil]
  have he : avg (sign f) = 2*avg f - 1 := by unfold sign; rw [avg_sub,avg_mul,avg_const]
  rw [he]
  exact add_le_add le_rfl (ent_le (sq_nonneg _))

theorem ordinary_of_profile {f : Fn a} (hp : GapProfile f) :
    H f ≤ fairConstant * I f := by
  let v := exp 1 / (12 + exp 1)
  have hl : 0 < v := by unfold v; positivity
  have hu : v < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : 24/(1-v) = 24+2*exp 1 := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    unfold v
    field_simp
    ring
  have h₂ : 2/v = (24+2*exp 1)/exp 1 := by unfold v; field_simp; ring
  have he := hp v hl hu
  rw [h₁,h₂,log_div (by positivity) (by positivity),log_exp,Delta,D_fair] at he
  rw [fairConstant,div_mul_eq_mul_div,le_div_iff₀ log2pos]
  linarith only [he,fair_empty_bound f]

theorem auxiliary_of_profile {f : Fn a} (hp : GapProfile f) :
    nats (fair a) f ≤ log (480/11) * Delta (fair a) f + log (40/9) * V (fair a) f := by
  have h := hp (9/20) (by norm_num) (by norm_num)
  rw [show (24:ℝ)/(1-9/20) = 480/11 by norm_num, show (2:ℝ)/(9/20) = 40/9 by norm_num] at h
  exact h

theorem corrected_low {f : Fn a} (hf : Boolean f) (hp : GapProfile f)
    (hu : 103 * V (fair a) f ≤ 50 * I f) : Bound (15/2) (fair a) f := by
  have h := hp (1/2) (by norm_num) (by norm_num)
  rw [show (24:ℝ)/(1-1/2) = 48 by norm_num,show (2:ℝ)/(1/2) = 4 by norm_num,log_four] at h
  have hl : 5 * log 48 ≤ 28 * log 2 := by
    have hz := log_le_log (by norm_num : (0:ℝ) < 48^5)
      (by norm_num : (48:ℝ)^5 ≤ 2^28)
    rw [log_pow,log_pow] at hz
    push_cast at hz
    exact hz
  have hd : 53 * V (fair a) f ≤ 50 * Delta (fair a) f := by
    rw [Delta,D_fair]; linarith
  apply le_of_mul_le_mul_right _ log2pos
  unfold nats at h
  have hn := delta_nonneg (fair a) hf
  linarith only [h, mul_le_mul_of_nonneg_right hl hn,
    mul_le_mul_of_nonneg_right hd log2pos.le,mul_nonneg hn log2pos.le]

/-- Every restriction is still a threshold. The constant contribution of
a fixed input moves from its score into the cutoff. -/
theorem LinearScore.pinned {w : Fn a} (hw : LinearScore w) (r : Pins a) :
    ∃ (u : Fn a) (c : ℝ), LinearScore u ∧ ∀ x, w (pin a r x) = u x + c := by
  induction hw with
  | nil => exact ⟨_,0,LinearScore.nil,fun _ => by simp⟩
  | single v =>
    cases r with
    | none => exact ⟨_,0,LinearScore.single v,fun _ => by simp [pin]⟩
    | some z => exact ⟨_,v * lit z,LinearScore.single 0,fun _ => by simp [pin]⟩
  | pair _ _ ih ig =>
    obtain ⟨r,s⟩ := r
    obtain ⟨f,c,hf,h⟩ := ih r
    obtain ⟨g,d,hg,k⟩ := ig s
    refine ⟨_,c+d,hf.pair hg,?_⟩
    rintro ⟨x,y⟩
    simp only [pin,h,k]
    ring

theorem Threshold.pinned {f : Fn a} (hf : Threshold f) (r : Pins a) :
    Threshold (restrict f r) := by
  obtain ⟨w,t,hw,h⟩ := hf
  obtain ⟨u,c,hu,he⟩ := hw.pinned r
  refine ⟨u,t-c,hu,?_⟩
  intro x
  simp only [restrict,Function.comp_apply,h,he,sub_le_iff_le_add]

end FEI
