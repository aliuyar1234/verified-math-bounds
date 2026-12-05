import Polya.Envelope
import Polya.StrictImprovement

noncomputable section
namespace Polya
open Set Filter Topology

def occupationOne (r p : ℝ) := (1-p^2)/(1+r^2-2*r*p)
def oldScore (a b r p : ℝ) := occupationOne r p*(a-r^2-b*p^2)
def perturbSlope (r p : ℝ) := occupationOne r p*p*(p-r)
def radialValue (a b r : ℝ) := envelope (Icc (-1:ℝ) 1) (oldScore a b r) (perturbSlope r)

private theorem num_nonneg {p : ℝ} (hp : p ∈ Icc (-1:ℝ) 1) : 0 ≤ 1-p^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]

private theorem denom_pos {r p : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hp : p ∈ Icc (-1:ℝ) 1) :
    0 < 1+r^2-2*r*p := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hp.2),sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)]

theorem active_derivative {a b r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hb : 0 < b) :
    ∃ d, HasDerivWithinAt (radialValue a b r) d (Ioi 0) 0 ∧
      (r^2 < a → d < 0) ∧ (a ≤ r^2 → d = 0) := by
  let K := Icc (-1:ℝ) 1
  let F := oldScore a b r
  let S := perturbSlope r
  have Kc : IsCompact K := isCompact_Icc
  have K0 : (0:ℝ) ∈ K := by constructor <;> norm_num
  have K1 : (1:ℝ) ∈ K := by constructor <;> norm_num
  have capCont : ContinuousOn (occupationOne r) K :=
    (continuousOn_const.sub (continuousOn_id.pow _)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun x hx => (denom_pos hr.le hr1 hx).ne'
  have cf : ContinuousOn F K := capCont.mul (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow _)))
  have cs : ContinuousOn S K := (capCont.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)
  obtain ⟨v,hv,mv⟩ := Kc.exists_isMaxOn ⟨0,K0⟩ cf
  let best := K ∩ F ⁻¹' Ici (F v)
  have hc : IsCompact best := cf.upperSemicontinuousOn.isCompact_inter_preimage_Ici Kc _
  obtain ⟨p,hp,mp⟩ := hc.exists_isMaxOn ⟨v,hv,show F v ≤ F v from le_rfl⟩ (cs.mono inter_subset_left)
  have eq : F p = F v := le_antisymm (mv hp.1) hp.2
  have maxp (t) (ht : t ∈ K) : F t ≤ F p := eq ▸ mv ht
  refine ⟨S p,envelope_right_derivative Kc ⟨0,K0⟩ cf cs hp.1 maxp (fun t ht he =>
    mp ⟨ht,show F v ≤ F t from (he.trans eq).ge⟩),?_,?_⟩
  · intro inside
    have hden := denom_pos hr.le hr1 hp.1
    have touch : (1-p^2)*(a-r^2-b*p^2) = (F p)*(1+r^2-2*r*p) := by
      dsimp [F,oldScore,occupationOne]; rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hden.ne']
    have hd (t) (ht : t ∈ K) : (1-t^2)*(a-r^2-b*t^2) ≤ (F p)*(1+r^2-2*r*t) := by
      have hh := maxp t ht
      change ((1-t^2)/(1+r^2-2*r*t))*(a-r^2-b*t^2) ≤ F p at hh
      rw [div_mul_eq_mul_div,div_le_iff₀ (denom_pos hr.le hr1 ht)] at hh
      exact hh
    exact (negative_active_slope hr hr1 (sub_pos.mpr inside) hb hp.1 touch hd).2.2
  · intro outside
    have cap0 : 0 ≤ occupationOne r p := div_nonneg (num_nonneg hp.1) (denom_pos hr.le hr1 hp.1).le
    have Fpos : 0 ≤ F p := by simpa [F,oldScore,occupationOne] using maxp 1 K1
    by_cases h : occupationOne r p = 0
    · simp [S,perturbSlope,h]
    · have hpos := lt_of_le_of_ne cap0 (Ne.symm h)
      have hpen : 0 ≤ a-r^2-b*p^2 := nonneg_of_mul_nonneg_right Fpos hpos
      have hp0 : p=0 := by
        by_contra hn
        nlinarith [mul_pos hb (sq_pos_of_ne_zero hn)]
      simp [S,perturbSlope,hp0]

end Polya
