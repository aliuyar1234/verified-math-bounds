import DiffBases.SingleSpill
import DiffBases.ShellRates

open MeasureTheory Set Real

namespace DiffBases.Certificate

attribute [local irreducible] List.foldl

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem twice (a : ℤ) : decode (2*a)=2*decode a := by unfold decode; push_cast; ring
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem strict_d : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem coef_bounds (i : Inputs) (b : Box) (a v : ℤ) (sl : Slope) :
    let q := singleValues i b a v sl
    divUp unit (dist i i.radius) ≤ q.coefficient ∧
    divUp (unit+divUp (singleFar i q.win q.eta q.nextFactor q.tail) q.factor) (dist i q.tail) ≤ q.coefficient ∧
    ∀ (j : ℕ), j ∈ List.range 12 → shellCoefficient i sl.radius q.rho q.eta q.factor q.nextFactor q.win a j ≤ q.coefficient := by
  let q := singleValues i b a v sl
  let F (j : ℕ) := shellCoefficient i sl.radius q.rho q.eta q.factor q.nextFactor q.win a j
  let A := divUp unit (dist i i.radius)
  let T := divUp (unit+divUp (singleFar i q.win q.eta q.nextFactor q.tail) q.factor) (dist i q.tail)
  have fold (l : List ℕ) (start : ℤ) :
      start ≤ l.foldl (fun w j ↦ max w (F j)) start ∧ ∀ j ∈ l, F j ≤ l.foldl (fun w j ↦ max w (F j)) start := by
    induction l generalizing start with
    | nil => simp
    | cons h t ih =>
      simp only [List.foldl_cons]
      have H := ih (max start (F h))
      refine ⟨(le_max_left _ _).trans H.1,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (le_max_right _ _).trans H.1
      · exact H.2 _ hj
  let upper := (List.range 12).foldl (fun w j ↦ max w (F j)) (max A T)
  have H : max A T ≤ upper ∧ ∀ (j : ℕ), j ∈ List.range 12 → F j ≤ upper := fold (List.range 12) (max A T)
  have hinit : A ≤ max A T := le_max_left A T
  have htail : T ≤ max A T := le_max_right A T
  have result := And.intro (hinit.trans H.1) (And.intro (htail.trans H.1) H.2)
  simpa only [upper,F,A,T,q,singleValues] using result

theorem single_rates {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x=1) {m L R : ℝ} {n : ℕ} (conf : LagConfiguration f m L n) (hn : n=1 ∨ n=2)
    (floor : ∀ᵐ z ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f z)
    {i : Inputs} (scalar : ScalarBounds i m R n) (C : Candidate i (densityLaw f) L) (bounds : ArcCosts i (densityLaw f) L)
    (hm : 0 ≤ m) (hr : 1/1000 ≤ decode i.radius) (hR : decode i.radius ≤ 39/1000) (hr2 : 0 < mul i.radius i.radius)
    (hδ : (∫ z, (1-cos (trialFrequency*z))*excess f m z) ≤ decode i.deficit)
    (b : Box) (a v : ℤ) (sl : Slope) (ha : 0 ≤ a) (hA : decode a ≤ C.seed.mass) (hv : C.seed.variance ≤ decode v)
    (dom : SingleDomainFacts i b sl (singleValues i b a v sl)) :
    let q := singleValues i b a v sl
    let B := circleBall L 0 (decode sl.radius)
    let ν := (densityLaw f).map (centeredCoordinate L C.center)
    0 < decode q.coefficient ∧ ∀ᵐ z ∂volume,
      (1-circleWindow L (decode i.radius) 0 z+(∫ y in Bᶜ, circleWindow L (decode q.rho) (y:AddCircle L) z ∂ν)/decode q.factor)*excess f m z ≤
        decode q.coefficient*((1-cos (trialFrequency*z))*excess f m z) := by
  let q := singleValues i b a v sl
  change SingleDomainFacts i b sl q at dom
  let s := decode sl.radius
  let r := decode i.radius
  let μ := densityLaw f
  let ν := μ.map (centeredCoordinate L C.center)
  let B := circleBall L 0 s
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (centeredCoordinate_measurable L C.center).aemeasurable).mpr inferInstance
  have hL := conf.period_pos
  have v0 : 0 ≤ C.seed.variance := C.seed.variance_eq.symm ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have hr' : 0 < r := by dsimp [r]; linarith
  obtain ⟨hρ,hsize,hfactor⟩ := convolution_parameters i.radius a v ((decoded_pos_iff _).mp hr') ha hA v0 hv
  change 0 < decode q.rho at hρ
  change r^2+C.seed.variance ≤ (decode q.rho)^2 at hsize
  obtain ⟨hη,hsize2,hfactor2⟩ := convolution_parameters q.rho a v ((decoded_pos_iff _).mp hρ) ha hA v0 hv
  change 0 < decode q.eta at hη
  change (decode q.rho)^2+C.seed.variance ≤ (decode q.eta)^2 at hsize2
  have hηlo : 1/1000 ≤ decode q.eta := by
    change 1/1000 ≤ r at hr
    nlinarith [sq_nonneg r]
  have hηhi : decode q.eta < 398/1000 := by
    have H := dom.eta_lt
    norm_num [unit] at H
    have HH : (q.eta:ℝ)<39800000000000 := by exact_mod_cast H
    unfold decode unit; linarith
  have hS : 2*s < 398/1000 := by
    have H := dom.shell_lt; norm_num [unit] at H
    have HH : (2:ℝ)*sl.radius < 39800000000000 := by exact_mod_cast H
    unfold s decode unit; linarith
  have hS' := strict_d dom.width
  change decode q.rho < s at hS'
  have ss : 0 ≤ sl.radius := (decoded_nonneg_iff _).mp ((monotone_d dom.rs).trans' hr'.le)
  have htail : 0 ≤ q.tail ∧ decode q.tail ≤ 2*s ∧ (n=2 ∨ decode q.tail ≤ 397/1000) := by
    rcases hn with rfl | rfl
    · have hfac : i.factor=1 := scalar.periodFactor
      have hh : q.tail=min (2*sl.radius) (15*unit/100) := by simp [q,singleValues,hfac]
      rw [hh,monotone_d.map_min,twice]
      exact ⟨le_min (by omega) (by decide),min_le_left _ _,Or.inr ((min_le_right _ _).trans (by norm_num [decode,unit]))⟩
    · have hfac : i.factor=2 := scalar.periodFactor
      have hh : q.tail=2*sl.radius := by simp [q,singleValues,hfac]
      rw [hh,twice]; exact ⟨by omega,le_rfl,Or.inl rfl⟩
  let spill (z : ℝ) := ∫ y in Bᶜ, circleWindow L (decode q.rho) (y:AddCircle L) z ∂ν
  have far (l : ℤ) (hl : decode l ≤ 398/1000) (hd : l ≤ q.eta ∨ 0 < dist i (l-q.eta)) (z : ℝ)
      (hz : decode l ≤ ‖(z:AddCircle L)‖) : spill z ≤ decode (singleFar i q.win q.eta q.nextFactor l) :=
    (outer_spill_le_potential ν L _ z Bᶜ).trans (single_far_bound hf hint hnn hi conf floor scalar C hm hδ hρ hηlo hηhi hsize2
      dom.next_pos hfactor2 hd hl z hz)
  have coeff := coef_bounds i b a v sl
  let ar := divUp unit (dist i i.radius)
  have hd := (decoded_pos_iff _).mpr dom.r_cost
  have hrecip := divUp_sound unit (dist i i.radius) dom.r_cost
  rw [show decode unit=1 by norm_num [decode,unit]] at hrecip
  have hAr : 0 < decode ar := (one_div_pos.mpr hd).trans_le hrecip
  refine ⟨hAr.trans_le (monotone_d coeff.1),?_⟩
  filter_upwards [excess_nonneg hnn floor] with z hn
  by_cases ho : excess f m z=0
  · simp [ho]
  let d := 1-cos (trialFrequency*z)
  let loss := 1-circleWindow L r 0 z
  let Z := ‖(z:AddCircle L)‖
  have h0 : 0 ≤ loss := sub_nonneg.mpr (max_le zero_le_one (sub_le_self _ (by positivity)))
  have h1 : loss ≤ 1 := sub_le_self _ (le_max_left _ _)
  have hsp : 0 ≤ spill z := integral_nonneg (fun _ ↦ le_max_left _ _)
  have d0 : 0 ≤ d := sub_nonneg.mpr (cos_le_one _)
  have hcost := conf.loss _ hr' (by dsimp [r]; linarith) z ho
  have hdist := dist_sound i ((decoded_pos_iff _).mp hr').le ((decoded_nonneg_iff _).mp (by rw [scalar.angle_eq]; exact trialFrequency_pos.le))
    (by rw [scalar.angle_eq]; unfold trialFrequency; linarith [pi_gt_d20])
  rw [scalar.angle_eq] at hdist
  have hw : loss ≤ decode ar*d := by
    have H := (mul_le_mul_of_nonneg_right hdist h0).trans hcost
    have hr' : loss ≤ (1/decode (dist i i.radius))*d := by rw [one_div_mul_eq_div]; exact (le_div_iff₀ hd).mpr (by linarith)
    exact hr'.trans (mul_le_mul_of_nonneg_right hrecip d0)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  change loss+spill z/decode q.factor ≤ decode q.coefficient*d
  by_cases early : Z ≤ s-decode q.rho
  · rw [show spill z=0 from early_spill_zero ν hρ early,zero_div,add_zero]
    exact hw.trans (mul_le_mul_of_nonneg_right (monotone_d coeff.1) d0)
  by_cases central : Z ≤ 2*s
  · obtain ⟨j,hlo,hhi⟩ := shell_cover ((decoded_pos_iff _).mp hρ).le ss (le_of_not_ge early) central
    let l := shellLow sl.radius q.rho j
    let u := shellHigh sl.radius q.rho j
    have hj : j.val ∈ List.range 12 := List.mem_range.mpr j.isLt
    obtain ⟨hld,hfar,hU⟩ := dom.shells _ hj
    have bound := shell_endpoints sl.radius q.rho (le_of_lt dom.width) ((decoded_pos_iff _).mp hρ).le j
    have lb : 0 ≤ l := (sub_nonneg.mpr dom.width.le).trans bound.1
    have ub := monotone_d bound.2.2.1
    rw [twice] at ub
    have join := monotone_d bound.2.2.2
    rw [fixed_sub] at join
    have hmass : decode a ≤ ν.real (circleBall L 0 r) := by
      change decode a ≤ ν.real (circleBall L (↑(0:ℝ):AddCircle L) r)
      rw [centered_ball_mass,add_zero,(seed_projection C.seed).1]
      exact hA
    have trans := transition_numeric C bounds hρ dom.rs join dom.arc_rho hU hmass z hhi
    let cap := min (singleFar i q.win q.eta q.nextFactor l)
      (mulUp (transitionHeight sl.radius u q.rho) (min (arc i q.rho) (max 0 (arc i (u+q.rho)-a))))
    have capOK : spill z ≤ decode cap := by
      rw [show decode cap=_ from monotone_d.map_min]
      exact le_min (far l (hlo.trans (central.trans hS.le)) hfar z hlo) trans
    have lcost := conf.integer_cost scalar.angle_eq lb (hlo.trans (central.trans hS.le)) z hlo ho (Or.inr (Or.inr (central.trans hS.le)))
    have loss2 : loss ≤ (decode u)^2/r^2 := by
      have H := le_max_right (0:ℝ) (1-Z^2/r^2)
      change 1-max 0 (1-‖(0:AddCircle L)-(z:AddCircle L)‖^2/r^2) ≤ _
      rw [zero_sub,norm_neg]
      linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hhi 2) (sq_nonneg r)]
    have H := shell_rate i.radius u q.factor cap (dist i l) ar dom.factor_pos capOK hsp h0 h1 loss2 hr2 hld lcost hw
    change loss+spill z/decode q.factor ≤ decode (shellCoefficient i sl.radius q.rho q.eta q.factor q.nextFactor q.win a j)*d at H
    exact H.trans (mul_le_mul_of_nonneg_right (monotone_d (coeff.2.2 _ hj)) d0)
  · have hz := htail.2.1.trans (le_of_not_ge central)
    have ht := conf.integer_cost scalar.angle_eq htail.1 (htail.2.1.trans hS.le) z hz ho
      (htail.2.2.elim Or.inl (fun hh ↦ Or.inr (Or.inl hh)))
    have H := tail_rate q.factor _ (dist i q.tail) dom.factor_pos (far q.tail (htail.2.1.trans hS.le) dom.tail_far z hz)
      hsp h0 h1 dom.tail_cost ht
    exact H.trans (mul_le_mul_of_nonneg_right (monotone_d coeff.2.1) d0)

end DiffBases.Certificate
