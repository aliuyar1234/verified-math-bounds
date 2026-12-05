import DiffBases.ProbeDomainFacts
import DiffBases.ProbeCombination
import DiffBases.ProbeDecomposition

open MeasureTheory Set Real

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem clipped_difference {M A : ℝ} {cap a : ℤ} (hm : M ≤ decode cap) (ha : decode a ≤ A) :
    M-A ≤ decode (max 0 (cap-a)) := by
  rw [monotone_d.map_max,fixed_sub]
  exact (sub_le_sub hm ha).trans (le_max_right _ _)

theorem probe_inner_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {i : Inputs} {L : ℝ} {k : ℤ}
    (C : Candidate i μ L) (bounds : ArcCosts i μ L) (period : trialFrequency*L=k*(2*π)) (hL : 1398/1000 ≤ L)
    (hk : i.curvature=3509148623108410) (hr : 0 < decode i.radius) (hR : decode i.radius ≤ 39/1000)
    (b : Box) (a up v frac mult : ℤ) (ha : 0 ≤ a) (hA : decode a ≤ C.seed.mass) (hup : C.seed.mass ≤ decode up)
    (hv : C.seed.variance ≤ decode v) (dom : ProbeDomainFacts i (probeValues i b a up v frac mult))
    (hpeak : (∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ) ≤ decode b.ph)
    (test : mulUp i.curvature (mulUp (i.radius*frac/100) (i.radius*frac/100)) < unit)
    {h J : ℤ} {over target charge : ℝ} (hh : 0 ≤ decode h) (hJ : over ≤ decode J)
    (payment :
      let q := probeValues i b a up v frac mult
      let ν := μ.map (centeredCoordinate L C.center)
      let B := circleBall L 0 (decode q.radius)
      target ≤ (∫ x in B, potential ν L (decode q.t) x ∂ν)+decode h*(1-ν.real B+over)+charge) :
    target ≤ decode ((probeValues i b a up v frac mult).rhs a h J)+charge := by
  let q := probeValues i b a up v frac mult
  change ProbeDomainFacts i q at dom
  let ν := μ.map (centeredCoordinate L C.center)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  let mass := C.seed.mass
  let br (s : ℝ) := circleBall L 0 s
  let s := decode q.radius
  let r := decode i.radius
  let t := decode q.t
  let T := decode (probeTail i.radius q.t v)
  let M := decode (probeMaximum i b q.t)
  have ht := (decoded_pos_iff _).mpr dom.t_pos
  have hrs' : i.radius+q.t ≤ q.radius := le_max_left _ _
  have hrs : i.radius ≤ q.radius := by have H := dom.t_pos; omega
  have hst : i.radius ≤ q.radius+q.t := by have H := dom.t_pos; omega
  have hrT : i.radius ≤ i.radius+q.t := by have H := dom.t_pos; omega
  have A : ν.real (br r)=mass := by
    change ν.real (circleBall L (↑(0:ℝ):AddCircle L) r)=mass
    rw [centered_ball_mass,add_zero]
    exact (seed_projection C.seed).1
  have maxI (x : ℝ) : potential ν L t x ≤ M :=
    C.probe_maximum bounds period hk b _ dom.t_pos hr dom.arc_t test hpeak x
  have tailI (x : ℝ) (hx : x ∉ br r) : (∫ y in br r, circleWindow L t (x:AddCircle L) y ∂ν) ≤ mass*T :=
    C.probe_tail (by linarith : 0 < L) dom.t_pos hv dom.tail hx
  have hM : 0 ≤ M := (integral_nonneg (μ:=ν) (fun y ↦ show 0 ≤ circleWindow L t (↑(0:ℝ):AddCircle L) y from le_max_left _ _)).trans (maxI 0)
  have hT : 0 ≤ T := by
    have H := (AddCircle.norm_coe_eq_abs_iff (p:=L) (x:=L/2) (by linarith : L ≠ 0)).mpr
      (by rw [abs_of_pos (by linarith : 0 < L/2),abs_of_pos (by linarith : 0 < L)])
    have hout : L/2 ∉ br r := by
      intro hx
      have hh := circleBall_zero_iff.mp hx
      rw [H,abs_of_pos (by linarith : 0 < L/2)] at hh
      change L/2 ≤ decode i.radius at hh; linarith
    have nonneg := (integral_nonneg (μ:=ν.restrict (br r)) (fun y ↦ show 0 ≤ circleWindow L t (↑(L/2):AddCircle L) y from le_max_left _ _)).trans (tailI _ hout)
    exact nonneg_of_mul_nonneg_right nonneg C.seed.mass_pos
  have pairs := probe_inner_pairs ν ht (monotone_d hrs) hT maxI (fun x hx ↦ by rw [A]; exact tailI x hx)
  change (∫ x in br s, potential ν L t x ∂ν) ≤ ν.real (br r)*M+ν.real (br r)*T*(ν.real (br (r+t))-ν.real (br r))+
    (ν.real (br s)-ν.real (br r))*(ν.real (br (s+t))-ν.real (br r)) at pairs
  rw [A] at pairs
  have inc (u : ℝ) (hu : r ≤ u) : mass ≤ ν.real (br u) := A.symm.trans_le (measureReal_mono (fun _ hx ↦
    circleBall_zero_iff.mpr ((circleBall_zero_iff.mp hx).trans hu)))
  have capS := C.projected_concentric (by linarith : 0 < L) bounds dom.arc_radius hrs ha hA hv
  have capB := C.projected_concentric (by linarith : 0 < L) bounds dom.arc_bulk hst ha hA hv
  have capC := C.projected_concentric (by linarith : 0 < L) bounds dom.arc_cross hrT ha hA hv
  rw [fixed_add] at capB capC
  have core : mass*M ≤ decode q.core := (mul_le_mul_of_nonneg_right hup hM).trans (mulUp_sound _ _)
  have cross := product_upper up (probeTail i.radius q.t v) (max 0 (concentric i a v (i.radius+q.t)-a)) C.seed.mass_pos.le hT
    (sub_nonneg.mpr (inc (r+t) (by linarith))) hup (le_refl T) (clipped_difference capC hA)
  apply probe_numeric_bound q a h J (sub_nonneg.mpr (inc s (monotone_d hrs))) hA (clipped_difference capS hA)
    (clipped_difference capB hA) hJ hh core cross
  change target ≤ (∫ x in br s, potential ν L t x ∂ν)+decode h*(1-ν.real (br s)+over)+charge at payment
  linarith

end DiffBases.Certificate
