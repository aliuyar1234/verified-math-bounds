import DiffBases.TrigEnclosures

open Real Set

namespace DiffBases

/-- One sine-cosine term, with an outward rational bound on its amplitude. -/
structure KernelTerm where
  frequency : ℚ
  cosine : ℚ
  sine : ℚ
  amplitudeBound : ℚ

namespace KernelTerm

def valid (v : KernelTerm) : Bool :=
  decide (0 ≤ v.amplitudeBound ∧ v.cosine^2+v.sine^2 ≤ v.amplitudeBound^2)

noncomputable def value (v : KernelTerm) (x : ℝ) :=
  v.cosine * cos (v.frequency*x) + v.sine * sin (v.frequency*x)

noncomputable def slope (v : KernelTerm) (x : ℝ) :=
  v.frequency * (-(v.cosine:ℝ)*sin (v.frequency*x)+v.sine*cos (v.frequency*x))

def curvature (v : KernelTerm) : ℚ := v.amplitudeBound*v.frequency^2/2

private theorem abs_value (v : KernelTerm) (hv : v.valid = true) (x : ℝ) : |v.value x| ≤ v.amplitudeBound := by
  simp only [valid,decide_eq_true_eq] at hv
  have ha : (0:ℝ) ≤ v.amplitudeBound := by exact_mod_cast hv.1
  have hb : (v.cosine:ℝ)^2+(v.sine:ℝ)^2 ≤ (v.amplitudeBound:ℝ)^2 := by exact_mod_cast hv.2
  let c := cos (v.frequency*x)
  let s := sin (v.frequency*x)
  have he : s^2+c^2=1 := sin_sq_add_cos_sq _
  have hs : (v.value x)^2 ≤ (v.amplitudeBound:ℝ)^2 := by
    change ((v.cosine:ℝ)*c+(v.sine:ℝ)*s)^2 ≤ _
    nlinarith [sq_nonneg ((v.cosine:ℝ)*s-(v.sine:ℝ)*c),congrArg (((v.cosine:ℝ)^2+(v.sine:ℝ)^2)*·) he]
  exact (sq_le_sq₀ (abs_nonneg _) ha).mp (by simpa only [sq_abs] using hs)

private theorem deriv_value (v : KernelTerm) : deriv v.value = v.slope := by
  ext x
  let w : ℝ := v.frequency
  have h : HasDerivAt (fun z : ℝ ↦ w*z) w x := by simpa using (hasDerivAt_id x).const_mul w
  have hd := ((h.cos).const_mul (v.cosine:ℝ)).add ((h.sin).const_mul (v.sine:ℝ))
  rw [show deriv v.value x = _ from hd.deriv]
  unfold slope
  dsimp [w]; ring

private theorem deriv_slope (v : KernelTerm) (x : ℝ) :
    deriv v.slope x = -(v.frequency:ℝ)^2*v.value x := by
  let w : ℝ := v.frequency
  have h : HasDerivAt (fun z : ℝ ↦ w*z) w x := by simpa using (hasDerivAt_id x).const_mul w
  have hd := (((h.sin).const_mul (-(v.cosine:ℝ))).add ((h.cos).const_mul (v.sine:ℝ))).const_mul w
  rw [show deriv v.slope x = _ from hd.deriv]
  unfold value
  dsimp [w]; ring

theorem tangent_error (v : KernelTerm) (hv : v.valid = true) (x z : ℝ) :
    |v.value z-v.value x-v.slope x*(z-x)| ≤ (v.curvature:ℝ)*(z-x)^2 := by
  by_cases he : x = z
  · subst z; simp
  have hcd : ContDiff ℝ 2 v.value := by unfold value; fun_prop
  obtain ⟨y,_,H⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) he hcd.contDiffOn
  have H' : taylorWithinEval v.value 1 (uIcc x z) x z = v.value x+v.slope x*(z-x) := by
    rw [taylorWithinEval_succ,taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (by unfold value; fun_prop) left_mem_uIcc]
    simp [deriv_value, mul_comm]
  rw [H',show iteratedDeriv (1+1) v.value y = -(v.frequency:ℝ)^2*v.value y by
    rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_value,deriv_slope]] at H
  rw [show v.value z-v.value x-v.slope x*(z-x) = v.value z-(v.value x+v.slope x*(z-x)) by ring,H]
  simp only [Nat.reduceAdd,Nat.factorial_two,Nat.cast_ofNat,abs_div,abs_mul,abs_neg]
  rw [abs_of_nonneg (sq_nonneg (v.frequency:ℝ)),abs_of_nonneg (sq_nonneg (z-x)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_left (abs_value v hv y) (sq_nonneg (v.frequency:ℝ))
  have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (z-x))
  unfold curvature; push_cast
  linarith

end KernelTerm

noncomputable def kernelValue (q : ℚ) (terms : List KernelTerm) (x : ℝ) :=
  (q:ℝ)+(terms.map (fun v ↦ v.value x)).sum

theorem kernel_tangent (q : ℚ) (terms : List KernelTerm)
    (h : ∀ v ∈ terms, v.valid = true) (x z : ℝ) :
    kernelValue q terms z ≤ kernelValue q terms x + (terms.map (fun v ↦ v.slope x)).sum*(z-x) +
      ((terms.map KernelTerm.curvature).sum : ℝ)*(z-x)^2 := by
  induction terms with
  | nil => simp [kernelValue]
  | cons v vs ih =>
    have hv := le_of_abs_le (v.tangent_error (h v List.mem_cons_self) x z)
    have H := ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
    simp only [kernelValue,List.map_cons,List.sum_cons,Rat.cast_add] at H ⊢
    linarith

/-- A lower bound at both grid nodes loses at most K times a quarter of
the squared cell width between those nodes. -/
theorem kernel_cell_lower (q : ℚ) (terms : List KernelTerm) (h : ∀ v ∈ terms, v.valid = true)
    {l z r bottom : ℝ} (hl : l ≤ z) (hr : z ≤ r)
    (hlow : bottom ≤ kernelValue q terms l) (hhigh : bottom ≤ kernelValue q terms r) :
    bottom-((terms.map KernelTerm.curvature).sum:ℝ)*(r-l)^2/4 ≤ kernelValue q terms z := by
  let K : ℝ := (terms.map KernelTerm.curvature).sum
  have hKr : (0:ℚ) ≤ (terms.map KernelTerm.curvature).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have H := h v hv
    simp only [KernelTerm.valid,decide_eq_true_eq] at H
    unfold KernelTerm.curvature
    exact div_nonneg (mul_nonneg H.1 (sq_nonneg _)) (by norm_num)
  have hK : 0 ≤ K := by dsimp only [K]; exact_mod_cast hKr
  change bottom-K*(r-l)^2/4 ≤ _
  rcases eq_or_lt_of_le (hl.trans hr) with he | hlt
  · have hh : l = z := by linarith
    subst z; simp [he,hhigh]
  have H₁ := mul_le_mul_of_nonneg_left (hlow.trans (kernel_tangent q terms h z l)) (sub_nonneg.mpr hr)
  have H₂ := mul_le_mul_of_nonneg_left (hhigh.trans (kernel_tangent q terms h z r)) (sub_nonneg.mpr hl)
  have h3 : bottom-K*(z-l)*(r-z) ≤ kernelValue q terms z := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hlt)).mp
    dsimp only [K]
    linarith
  nlinarith [mul_nonneg hK (sq_nonneg (2*z-l-r))]

end DiffBases
