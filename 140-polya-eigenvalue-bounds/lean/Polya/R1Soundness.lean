import Polya.R1Majorant
import Polya.R1Cover
import Polya.Shell

noncomputable section
namespace Polya.R1
open MeasureTheory intervalIntegral

structure Occupation (r f p E : ℝ) : Prop where
  nonneg : 0 ≤ f
  atMostOne : f ≤ 1
  energy : p^2 ≤ E
  atMostUnitEnergy : E ≤ 1
  gram : f*(r-p)^2 ≤ (1-f)*(E-p^2)

def score (z : Trial) (r f p E : ℝ) : ℝ :=
  f*objective z.A z.K z.U0 z.U2 z.b z.h z.d r p E

/-- This includes an individual admissible choice, its angular average, and
the pointwise supremum of all choices. -/
def Profile (z : Trial) (G : ℝ → ℝ) : Prop :=
  ∀ r, 0 ≤ r → ∀ u, (∀ f p E, Occupation r f p E → score z r f p E ≤ u) → G r ≤ u

def radial (n : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ := (n:ℝ)*r^(n-1)*G r

private theorem constant_integral {n : ℕ} (hn : 0 < n) (l r c : ℝ) :
    (∫ x in l..r, (n:ℝ)*x^(n-1)*c) = c*(r^n-l^n) := by
  rw [intervalIntegral.integral_mul_const]
  have hi := radial_monomial n 0 hn l r
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [pow_zero,mul_one,Nat.cast_zero,add_zero,div_self hn',one_mul] at hi
  rw [hi]; ring

private theorem constant_upper {n : ℕ} (hn : 0 < n) {G : ℝ → ℝ} {l r : ℚ} (hl : 0 ≤ l)
    (hlr : l ≤ r) (hi : IntervalIntegrable (radial n G) volume l r)
    {C : ℝ} (hC : ∀ x ∈ Set.Icc (l:ℝ) (r:ℝ), G x ≤ C) :
    (∫ x in (l:ℝ)..(r:ℝ), radial n G x) ≤ C*((r:ℝ)^n-(l:ℝ)^n) := by
  rw [← constant_integral hn]
  apply intervalIntegral.integral_mono_on (by exact_mod_cast hlr) hi (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  have hx0 : 0 ≤ x := (show (0:ℝ) ≤ l by exact_mod_cast hl).trans hx.1
  exact mul_le_mul_of_nonneg_left (hC x hx) (by positivity)

private theorem coarse_real (z : Trial) {l R a : ℚ} {r p E : ℝ}
    (hb : 0 < z.b) (hd : 0 < z.d) (hl : 0 ≤ l) (hr : r ∈ Set.Icc (l:ℝ) (R:ℝ))
    (hp : p^2 ≤ E) (hE : E ≤ 1) :
    objective z.A z.K z.U0 z.U2 z.b z.h z.d r p E +
      max 0 ((coarseTerms z l R a).1 : ℝ)*(E-p^2) ≤ ((coarseTerms z l R a).2 : ℝ) := by
  have h := coarse_majorant (A := (z.A:ℝ)) (K := (z.K:ℝ)) (U := (z.U0:ℝ)) (V := (z.U2:ℝ))
    (b := (z.b:ℝ)) (h := (z.h:ℝ)) (d := (z.d:ℝ)) (l := (l:ℝ)) (R := (R:ℝ)) (t := (a:ℝ))
    (by exact_mod_cast hb) (by exact_mod_cast hd.le) hp hE (by exact_mod_cast hl) hr.1 hr.2
  unfold coarseTerms
  push_cast
  exact h

theorem cell_integral {z : Trial} (hn : 0 < z.n) (hb : 0 < z.b) (hd : 0 < z.d)
    {l : ℚ} (hl : 0 ≤ l) (c : Cell) (hc : cellOK z l c = true)
    {G : ℝ → ℝ} (hG : Profile z G)
    (hi : IntervalIntegrable (radial z.n G) volume l c.right) :
    (∫ x in (l:ℝ)..(c.right:ℝ), radial z.n G x) ≤ (c.ticks:ℝ)/10^18 := by
  obtain ⟨R,method,ticks⟩ := c
  change (∫ x in (l:ℝ)..(R:ℝ), radial z.n G x) ≤ (ticks:ℝ)/10^18
  cases method with
  | polynomial y q t =>
    simp only [cellOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨hlr,hq,hcost⟩ := hc
    apply le_trans _ (show (polynomialCost z l R y q t : ℝ) ≤ (ticks:ℝ)/10^18 by
      have hh := (Rat.cast_le (K := ℝ)).mpr hcost
      push_cast at hh; exact hh)
    rw [← polynomial_integral_exact z hn]
    apply intervalIntegral.integral_mono_on (by exact_mod_cast hlr.le) hi
      (by apply Continuous.intervalIntegrable; unfold quartic; fun_prop)
    intro x hx
    have hx0 : 0 ≤ x := (show (0:ℝ) ≤ l by exact_mod_cast hl).trans hx.1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hG x hx0
    intro f p E ho
    exact polynomial_majorant (by exact_mod_cast hb) (by exact_mod_cast hd)
      (by exact_mod_cast hq) ho.nonneg ho.atMostOne ho.energy ho.atMostUnitEnergy ho.gram
  | coarse a =>
    simp only [cellOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨hlr,hcost⟩ := hc
    apply le_trans (constant_upper hn hl hlr.le hi (C := ((coarseTerms z l R a).2:ℝ)) ?_)
    · have hh := (Rat.cast_le (K := ℝ)).mpr hcost
      push_cast at hh; exact hh
    intro x hx
    apply hG x ((show (0:ℝ) ≤ l by exact_mod_cast hl).trans hx.1)
    intro f p E ho
    have h := coarse_real z hb hd hl hx ho.energy ho.atMostUnitEnergy (a := a)
    have h0 := mul_nonneg (le_max_left 0 ((coarseTerms z l R a).1:ℝ)) (sub_nonneg.mpr ho.energy)
    have H0 : 0 ≤ ((coarseTerms z l R a).2:ℝ) := by exact_mod_cast le_max_left 0 _
    unfold score
    apply le_trans (b := f * ((coarseTerms z l R a).2:ℝ)) (mul_le_mul_of_nonneg_left (by linarith only [h,h0]) ho.nonneg)
    simpa using mul_le_mul_of_nonneg_right ho.atMostOne H0
  | tail a =>
    simp only [cellOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨hlr,⟨⟨hl1,hue⟩,hcost⟩⟩ := hc
    let ue : ℝ := (coarseTerms z l R a).1
    let H : ℝ := (coarseTerms z l R a).2
    have hpos : 0 < ue := by dsimp [ue]; exact_mod_cast hue
    have hls : (1:ℝ) < l := by exact_mod_cast hl1
    have den : 0 < 4*ue*((l:ℝ)-1)^2 := by positivity
    apply le_trans (constant_upper hn hl hlr.le hi (C := H^2/(4*ue*((l:ℝ)-1)^2)) ?_)
    · rw [div_mul_eq_mul_div, div_le_iff₀ den]
      have hh := (Rat.cast_le (K := ℝ)).mpr hcost
      push_cast at hh; exact hh
    intro x hx
    apply hG x ((show (0:ℝ) ≤ l by exact_mod_cast hl).trans hx.1)
    intro f p E ho
    have h := coarse_real z hb hd hl hx ho.energy ho.atMostUnitEnergy (a := a)
    change _ + max 0 ue*(E-p^2) ≤ H at h
    rw [max_eq_right hpos.le] at h
    apply tail_product ho.nonneg h (sub_nonneg.mpr ho.energy) hpos (sub_pos.mpr hls)
    have hp : p ≤ 1 := by nlinarith [ho.energy,ho.atMostUnitEnergy,sq_nonneg (p-1)]
    calc
      _ ≤ f*(x-p)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hls.le) (by linarith [hx.1]) 2) ho.nonneg
      _ ≤ _ := ho.gram.trans (by nlinarith [mul_nonneg ho.nonneg (sub_nonneg.mpr ho.energy)])

private theorem cell_increases {z l c} (hc : cellOK z l c = true) : l < c.right := by
  unfold cellOK at hc
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1

private theorem cells_integral {z : Trial} (hn : 0 < z.n) (hb : 0 < z.b) (hd : 0 < z.d)
    {G : ℝ → ℝ} (hG : Profile z G) (hi : ∀ l r, IntervalIntegrable (radial z.n G) volume l r)
    (cs : List Cell) {l r : ℚ} {t : ℕ} (hl : 0 ≤ l) (hc : checkCells z l cs r t = true) :
    l ≤ r ∧ (∫ x in (l:ℝ)..(r:ℝ), radial z.n G x) ≤ (t:ℝ)/10^18 := by
  induction cs generalizing l t with
  | nil =>
    simp [checkCells] at hc
    obtain ⟨rfl,rfl⟩ := hc
    simp
  | cons c cs ih =>
    simp only [checkCells, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
    obtain ⟨⟨hc,ht⟩,rest⟩ := hc
    have hlc := (cell_increases hc).le
    obtain ⟨hr,hu⟩ := ih (hl.trans hlc) rest
    refine ⟨hlc.trans hr, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi l c.right) (hi c.right r)]
    have hcell := cell_integral hn hb hd hl c hc hG (hi _ _)
    rw [Nat.cast_sub ht] at hu
    linarith

theorem cover_integral {z : Trial} (hn : 0 < z.n) (hb : 0 < z.b) (hd : 0 < z.d)
    {G : ℝ → ℝ} (hG : Profile z G) (hi : ∀ l r, IntervalIntegrable (radial z.n G) volume l r)
    {l r : ℚ} {t : ℕ} (hc : Cover z l r t) (hl : 0 ≤ l) :
    l ≤ r ∧ (∫ x in (l:ℝ)..(r:ℝ), radial z.n G x) ≤ (t:ℝ)/10^18 := by
  induction hc with
  | chunk cs hc => exact cells_integral hn hb hd hG hi cs hl hc
  | @join l m r a b left right ih1 ih2 =>
    obtain ⟨hlm,h1⟩ := ih1 hl
    obtain ⟨hmr,h2⟩ := ih2 (hl.trans hlm)
    refine ⟨hlm.trans hmr,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi l m) (hi m r), Nat.cast_add]
    linarith

theorem cutoff_nonpositive {z : Trial} {R : ℚ} (hz : z.cutoffOK R = true) {G : ℝ → ℝ}
    (hG : Profile z G) (x : ℝ) (hx : (R:ℝ) ≤ x) : G x ≤ 0 := by
  simp only [Trial.cutoffOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,ha⟩,hb⟩,hg⟩,hd⟩,hdecay⟩,hR⟩,hcut⟩ := hz
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  apply hG x (hr.le.trans hx)
  intro f p E ho
  have h := cutoff_majorant (A := (z.A:ℝ)) (K := (z.K:ℝ)) (U := (z.U0:ℝ))
    (V := (z.U2:ℝ)) (b := (z.b:ℝ)) (h := (z.h:ℝ)) (d := (z.d:ℝ))
    (r := x) (by exact_mod_cast hb) (by exact_mod_cast hd.le) ho.energy ho.atMostUnitEnergy
  apply mul_nonpos_of_nonneg_of_nonpos ho.nonneg (h.trans ?_)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2)
    (show (0:ℝ) ≤ (z.K:ℝ)+min 0 (z.U2:ℝ)-(z.h:ℝ)^2/(4*((z.b:ℝ)+max 0 (z.U0:ℝ))) by
      exact_mod_cast hdecay.le)
  have hc : (z.A:ℝ)-min 0 (z.U0:ℝ) ≤ ((z.K:ℝ)+min 0 (z.U2:ℝ)-
      (z.h:ℝ)^2/(4*((z.b:ℝ)+max 0 (z.U0:ℝ))))*(R:ℝ)^2 := by exact_mod_cast hcut
  linarith

/-- Uniform inequality for the complete radial integral including all frequencies. -/
theorem full_integral {z : Trial} {R : ℚ} {ticks : ℕ} (hz : z.cutoffOK R = true)
    (hc : Cover z 0 R ticks) {G : ℝ → ℝ} (hG : Profile z G) (hi : Integrable (radial z.n G)) :
    (∫ x in Set.Ioi (0:ℝ), radial z.n G x) ≤ (ticks:ℝ)/10^18 := by
  have hz' := hz
  simp only [Trial.cutoffOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hz'
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,_⟩,hb⟩,_⟩,hd⟩,_⟩,hR⟩,_⟩ := hz'
  have hu := (cover_integral hn hb hd hG (fun _ _ => hi.intervalIntegrable) hc le_rfl).2
  have hpos : (0:ℝ) ≤ R := by exact_mod_cast hR.le
  simp only [Rat.cast_zero,intervalIntegral.integral_of_le hpos] at hu
  have tail : (∫ x in Set.Ioi (R:ℝ), radial z.n G x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hh := cutoff_nonpositive hz hG x (le_of_lt hx)
    have hx0 := hpos.trans (le_of_lt hx)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
  have hsplit : Set.Ioc (0:ℝ) R ∪ Set.Ioi (R:ℝ) = Set.Ioi (0:ℝ) := by
    ext x; simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]; constructor <;> intro hx <;> grind
  rw [← hsplit,setIntegral_union (by exact Set.disjoint_left.mpr fun x hx hx' => (not_lt_of_ge hx.2) hx')
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith

end Polya.R1
