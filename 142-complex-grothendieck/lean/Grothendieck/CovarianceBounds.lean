import Grothendieck.TaylorTail
import Grothendieck.KernelAnalytic
import Mathlib.Analysis.Complex.AbsMax

open MeasureTheory Metric Set Complex

namespace Grothendieck.Covariance

def realSquare (p r s : ℝ) := r^2*s*(1-p+3*p*r^2-4*p*r^2*s)^2
def modulusSquare (p r s : ℝ) := r^2*((1-p+p*r^2)^2-4*p*(1-p)*r^2*s)
def numerator (p r s : ℝ) := (1+modulusSquare p r s)^2-4*realSquare p r s
def denominator (p r s : ℝ) := 1-realSquare p r s
def massTest (p q r M s : ℝ) :=
  M^2*denominator p r s^2*denominator q r s^2-numerator p r s*numerator q r s

noncomputable def cov (p : ℝ) (z : ℂ) : ℂ := z*(1-(p:ℂ)-p*z^2)

private theorem normSquare (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

private theorem sphere_polynomials {r : ℝ} (hr : 0<r) {z : ℂ} (hz : z∈sphere 0 r) (p : ℝ) :
    let s := z.re^2/r^2
    0≤s ∧ s≤1 ∧ (cov p z).re^2=realSquare p r s ∧ ‖cov p z‖^2=modulusSquare p r s := by
  have hh : ‖z‖=r := by simpa using hz
  have hs := normSquare z
  rw [hh] at hs
  have hre : (cov p z).re = z.re * (1-p + 3*p*‖z‖^2 -4*p*z.re^2) := by
    rw [normSquare z]
    simp [cov,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  have hn : ‖cov p z‖^2 = ‖z‖^2*((1-p+p*‖z‖^2)^2-4*p*(1-p)*z.re^2) := by
    rw [cov,norm_mul,mul_pow]
    simp only [normSquare]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hh] at hre hn
  refine ⟨by positivity, (div_le_one (sq_pos_of_pos hr)).mpr (by nlinarith [sq_nonneg z.im]),?_,?_⟩
  · rw [hre]; unfold realSquare; field_simp [hr.ne']
  · rw [hn]; unfold modulusSquare; field_simp [hr.ne']

private theorem den_norm (u : ℂ) : ‖1-u^2‖^2=(1+‖u‖^2)^2-4*u.re^2 := by
  rw [normSquare,normSquare]
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem re_inside {P : ℂ → ℂ} (hP : Differentiable ℂ P) {r L : ℝ} (hr : 0<r)
    (hs : ∀ z∈sphere 0 r, |(P z).re| ≤ L) {z : ℂ} (hz : z∈closedBall 0 r) :
    |(P z).re| ≤ L := by
  have aux {G : ℂ → ℂ} (hg : Differentiable ℂ G) (hh : ∀ u∈sphere 0 r, (G u).re ≤ L) :
      (G z).re ≤ L := by
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball 0 r) isBounded_ball (hg.cexp.diffContOnCl)
    · rw [frontier_ball _ hr.ne']
      intro u hu
      rw [Complex.norm_exp,Real.exp_le_exp]; exact hh _ hu
    · rwa [closure_ball _ hr.ne']
  exact abs_le.mpr ⟨by
    have hh := aux hP.neg (fun u hu => (neg_le_abs _).trans (hs u hu))
    simpa using neg_le.mp hh, aux hP (fun u hu => (le_abs_self _).trans (hs u hu))⟩

theorem strip {p r L : ℝ} (hr : 0<r) (hL : 0≤L) (h1 : L<1)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0≤L^2-realSquare p r s) {z : ℂ} (hz : z∈closedBall 0 r) :
    |(cov p z).re| < 1 := by
  apply lt_of_le_of_lt (re_inside (P:=cov p) (by unfold cov; fun_prop) hr _ hz) h1
  intro u hu
  obtain ⟨hs,hs',he,_⟩ := sphere_polynomials hr hu p
  have hh := h _ ⟨hs,hs'⟩
  rw [← he] at hh
  exact (sq_le_sq₀ (abs_nonneg _) hL).mp (by rwa [sq_abs,← sub_nonneg])

theorem circle_mass {p q r M : ℝ} (hr : 0<r) (hM : 0≤M)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0≤massTest p q r M s) {z : ℂ} (hz : z∈sphere 0 r)
    (hp : |(cov p z).re|<1) (hq : |(cov q z).re|<1) :
    ‖1-(cov p z)^2‖/(1-(cov p z).re^2) * (‖1-(cov q z)^2‖/(1-(cov q z).re^2)) ≤ M := by
  obtain ⟨h0,h1,pa,pb⟩ := sphere_polynomials hr hz p
  obtain ⟨_,_,qa,qb⟩ := sphere_polynomials hr hz q
  have hn := h _ ⟨h0,h1⟩
  simp only [massTest,denominator,numerator,← pa,← pb,← qa,← qb,← den_norm] at hn
  have pos (x : ℂ) (hx : |x.re|<1) : 0<1-x.re^2 := by
    have h := (sq_lt_sq₀ (abs_nonneg x.re) zero_le_one).2 hx
    simpa [sq_abs] using sub_pos.mpr h
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (pos _ hp) (pos _ hq))]
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hM (mul_nonneg (pos _ hp).le (pos _ hq).le))).mp
  nlinarith only [hn]

end Grothendieck.Covariance
