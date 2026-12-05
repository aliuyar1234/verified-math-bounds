import Polya.R1Soundness

noncomputable section
namespace Polya.R1
open MeasureTheory

def c₁ (x E : ℝ) := E-x^2
def c₂ (x p : ℝ) := p^2-x*p
def c₃ (n : ℕ) (x p : ℝ) := x^2+(2/(n:ℝ))*x*p-1
def c₄ (n : ℕ) (x E : ℝ) := 1-(2+4/(n:ℝ))*E+(1+4/(n:ℝ))*x^2*E
def c₅ (x E : ℝ) := E^2-x^2*E

/-- Scalar moment relaxation in radial variables. These are precisely the
five signed Fourier constraints, before selecting any trial. -/
structure ScalarState (n : ℕ) where
  f : ℝ → ℝ
  p : ℝ → ℝ
  E : ℝ → ℝ
  point : ∀ x, 0 ≤ x → Occupation x (f x) (p x) (E x)
  finiteMoment : ∀ a b c d e g : ℝ, Integrable (fun x => radial n f x *
    (a+b*c₁ x (E x)+c*c₂ x (p x)+d*c₃ n x (p x)+e*c₄ n x (E x)+g*c₅ x (E x)))
  moment₁ : ∫ x in Set.Ioi (0:ℝ), radial n f x * c₁ x (E x) = 0
  moment₂ : ∫ x in Set.Ioi (0:ℝ), radial n f x * c₂ x (p x) ≤ 0
  moment₃ : ∫ x in Set.Ioi (0:ℝ), radial n f x * c₃ n x (p x) ≤ 0
  moment₄ : ∫ x in Set.Ioi (0:ℝ), radial n f x * c₄ n x (E x) ≤ 0
  moment₅ : ∫ x in Set.Ioi (0:ℝ), radial n f x * c₅ x (E x) ≤ 0

def ScalarState.mass {n : ℕ} (s : ScalarState n) := ∫ x in Set.Ioi (0:ℝ), radial n s.f x

theorem scalar_budget (z : Trial) (s : ScalarState z.n) (hb : 0 ≤ z.b) (hg : 0 ≤ z.g) (hd : 0 ≤ z.d) :
    let G := fun x => score z x (s.f x) (s.p x) (s.E x)
    Integrable (radial z.n G) ∧ (z.a-1:ℝ)*s.mass ≤ ∫ x in Set.Ioi (0:ℝ), radial z.n G x := by
  let G := fun x => score z x (s.f x) (s.p x) (s.E x)
  let W := radial z.n s.f
  let F₁ := fun x => W x * c₁ x (s.E x)
  let F₂ := fun x => W x * c₂ x (s.p x)
  let F₃ := fun x => W x * c₃ z.n x (s.p x)
  let F₄ := fun x => W x * c₄ z.n x (s.E x)
  let F₅ := fun x => W x * c₅ x (s.E x)
  have i0 : Integrable W := by simpa [W] using s.finiteMoment 1 0 0 0 0 0
  have i1 : Integrable F₁ := by simpa [W,F₁] using s.finiteMoment 0 1 0 0 0 0
  have i2 : Integrable F₂ := by simpa [W,F₂] using s.finiteMoment 0 0 1 0 0 0
  have i3 : Integrable F₃ := by simpa [W,F₃] using s.finiteMoment 0 0 0 1 0 0
  have i4 : Integrable F₄ := by simpa [W,F₄] using s.finiteMoment 0 0 0 0 1 0
  have i5 : Integrable F₅ := by simpa [W,F₅] using s.finiteMoment 0 0 0 0 0 1
  let Q : ℝ → ℝ := fun x => (z.a-1:ℝ)*W x - (z.u:ℝ)*F₁ x - (z.b:ℝ)*F₂ x -
    F₃ x - (z.g:ℝ)*F₄ x - (z.d:ℝ)*F₅ x
  have id : radial z.n G = Q := by
    funext x
    dsimp [radial,G,Q,W,F₁,F₂,F₃,F₄,F₅,score,objective,c₁,c₂,c₃,c₄,c₅,Trial.A,Trial.U0,Trial.U2,Trial.h,Trial.K]
    push_cast
    ring
  change Integrable (radial z.n G) ∧ _ ≤ ∫ x in Set.Ioi (0:ℝ), radial z.n G x
  rw [id]
  have iQ : Integrable Q :=
    (((((i0.const_mul _).sub (i1.const_mul _)).sub (i2.const_mul _)).sub i3).sub (i4.const_mul _)).sub (i5.const_mul _)
  refine ⟨iQ,?_⟩
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have J0 : Integrable W μ := i0.restrict
  have J1 : Integrable F₁ μ := i1.restrict
  have J2 : Integrable F₂ μ := i2.restrict
  have J3 : Integrable F₃ μ := i3.restrict
  have J4 : Integrable F₄ μ := i4.restrict
  have J5 : Integrable F₅ μ := i5.restrict
  have integ : (∫ x, Q x ∂μ) =
      (z.a-1:ℝ)*s.mass - (z.u:ℝ)*(∫ x, F₁ x ∂μ) - (z.b:ℝ)*(∫ x, F₂ x ∂μ) -
      (∫ x, F₃ x ∂μ) - (z.g:ℝ)*(∫ x, F₄ x ∂μ) - (z.d:ℝ)*(∫ x, F₅ x ∂μ) := by
    dsimp only [Q]
    have J01 := (J0.const_mul ((z.a:ℝ)-1)).sub (J1.const_mul (z.u:ℝ))
    have J02 := J01.sub (J2.const_mul (z.b:ℝ))
    have J03 := J02.sub J3
    have J04 := J03.sub (J4.const_mul (z.g:ℝ))
    erw [integral_sub J04 (J5.const_mul (z.d:ℝ)), integral_sub J03 (J4.const_mul (z.g:ℝ)),
      integral_sub J02 J3, integral_sub J01 (J2.const_mul (z.b:ℝ)),
      integral_sub (J0.const_mul ((z.a:ℝ)-1)) (J1.const_mul (z.u:ℝ))]
    simp only [integral_const_mul]
    rfl
  change _ ≤ ∫ x, Q x ∂μ
  rw [integ,show (∫ x, F₁ x ∂μ) = 0 from s.moment₁]
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ z.b by exact_mod_cast hb) s.moment₂
  have h4 := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ z.g by exact_mod_cast hg) s.moment₄
  have h5 := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ z.d by exact_mod_cast hd) s.moment₅
  change _*(∫ x, F₂ x ∂μ) ≤ 0 at h2
  change _*(∫ x, F₄ x ∂μ) ≤ 0 at h4
  change _*(∫ x, F₅ x ∂μ) ≤ 0 at h5
  linarith [show (∫ x, F₃ x ∂μ) ≤ 0 from s.moment₃]

theorem coefficient_of_cover {z : Trial} {R c : ℚ} {t : ℕ} (hz : z.cutoffOK R = true)
    (hc : Cover z 0 R t) (h0 : 0 ≤ c) (hroot : c^z.n*((t:ℚ)/10^18)^2 ≤ (z.a-1)^2)
    (s : ScalarState z.n) (hs : 0 < s.mass) : (c:ℝ) ≤ s.mass ^ (-(2:ℝ)/z.n) := by
  have hz' := hz
  simp only [Trial.cutoffOK, Bool.and_eq_true_iff, decide_eq_true_eq] at hz'
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,ha⟩,hb⟩,hg⟩,hd⟩,_⟩,_⟩,_⟩ := hz'
  obtain ⟨hi,hbudget⟩ := scalar_budget z s hb.le hg hd.le
  let G := fun x => score z x (s.f x) (s.p x) (s.E x)
  have hG : Profile z G := fun x hx _ h => h _ _ _ (s.point x hx)
  have hu := full_integral hz hc hG hi
  have hpos : (0:ℝ) < (z.a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ha)
  have hM : s.mass ≤ ((t:ℝ)/10^18)/((z.a:ℝ)-1) := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]; exact hbudget.trans hu
  apply Polya.Shell.coefficient_of_mass_bound hn hs hM
  refine ⟨by exact_mod_cast h0,?_⟩
  have hh := (Rat.cast_le (K := ℝ)).mpr hroot
  push_cast at hh
  rw [div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos hpos)]
  simpa using hh

end Polya.R1
