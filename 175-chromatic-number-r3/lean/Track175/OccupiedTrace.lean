module

public import Track175.TraceOps
public import Track175.TraceIdentity

@[expose] public section

noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Rotation MeasureTheory Real
set_option maxHeartbeats 650000

variable {A : Set Torus} {p : ℝ}

def full (p : ℝ) (A : Set Torus) (l i j : ℕ) := fullEnergy p A (R i) (R j) l
def shells (A : Set Torus) (p : ℝ) (l i : ℕ) := proj A p (R i) l
def occAug (A : Set Torus) (p : ℝ) : Family := fun i =>
  if i = 18 then 1 else shells A p 0 i
def vac (p : ℝ) (A : Set Torus) (l : ℕ) : Form := fun i j =>
  full p A l i j - occ p A l i j

theorem R_nn (i : ℕ) : 0 ≤ R i := by unfold R; positivity
theorem R_unit : R 18 = 1 := by
  have hh : radiusAt 18 = 1000 := by decide +kernel
  rw [R,hh]; norm_num

theorem occ_model (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    Model A (X A p 0) (shells A p l) (occ p A l) := by
  refine ⟨good hA _ _,fun _ => proj_field hA _ _ _,?_⟩
  intro i j
  rw [shells,shells,proj_occupied hA hd,ite_eq_left rfl]
  rfl

theorem vac_model (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    Model A (vacancy A p) (shells A p l) (vac p A l) :=
  ⟨vacancy_good hA p,fun _ => proj_field hA _ _ _,fun _ _ => proj_vacant hA hd p _ _ l⟩

theorem occ_sym (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    Sym (occ p A l) := by
  intro i j
  have hm := occ_model hA hd p l
  rw [← hm.exp, ← hm.exp, mul_comm (shells A p l i)]

theorem occ_unit (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A)
    (l i : ℕ) : occ p A l i 18 = 0 := by
  obtain ⟨ε,hε,he⟩ := unit_proj hg
  rw [← (occ_model hA hd p l).exp, mul_comm (shells A p l i),← mul_assoc,
    show shells A p l 18 = proj A p (R 18) l from rfl, R_unit, he 1 (by simpa using hε) l,zero_mul]
  simp [E]

theorem occ_block (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A)
    (l : ℕ) (M : Rows) : trace 19 M (occ p A l) = trace 18 M (occ p A l) := by
  rw [trace_border 18 _ (occ_sym hA hd p l)]
  simp [occ_unit hA hd hg]

theorem occ_mean (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (i : ℕ) :
    E A (X A p 0 * shells A p 0 i) = F p A (radiusAt i) := by
  rw [shells,proj_avg hA _ _ _ (good hA p 0).field]
  have he (g : Group3) : E A (X A p 0 * X A p (R i • north g)) = F p A (radiusAt i) := by
    rw [pair hA hd,sub_zero,norm_smul,north_unit,Real.norm_eq_abs,abs_of_nonneg (R_nn i),mul_one]
    rfl
  simp only [he,zonal,Legendre.P,Nat.cast_zero,mul_zero,zero_add,one_mul]
  simp

def covarCost (p : ℝ) (A : Set Torus) :=
  (∑ i ∈ Finset.range 18, 2*(rowAt covariance i 18:ℝ)*F p A (radiusAt i)) +
    (rowAt covariance 18 18:ℝ)

theorem covariance_bound (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    0 ≤ trace 18 covariance (occ p A 0) + covarCost p A := by
  let G := FGram A (X A p 0) (occAug A p)
  have hc : ∀ i, Field (occAug A p i) := by
    intro i
    unfold occAug
    split
    · exact Field.const _
    · exact proj_field hA _ _ _
  have hn : 0 ≤ trace 19 covariance G := gram_trace (good hA _ _) hc covar_ok.1 covar_ok.2
  have hb (i : ℕ) (hi : i < 18) : occAug A p i = shells A p 0 i := by
    rw [occAug,ite_eq_right (by omega)]
  have he : occAug A p 18 = 1 := by simp [occAug]
  have h1 : trace 18 covariance G = trace 18 covariance (occ p A 0) := by
    apply trace_congr
    intro i j hi hj
    unfold G FGram
    rw [hb i hi,hb j hj,(occ_model hA hd p 0).exp]
  have h2 : (∑ i ∈ Finset.range 18, 2*(rowAt covariance i 18:ℝ)*G i 18) =
      ∑ i ∈ Finset.range 18, 2*(rowAt covariance i 18:ℝ)*F p A (radiusAt i) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold G FGram
    rw [he,mul_one,hb i (Finset.mem_range.mp hi),occ_mean hA hd]
  have h3 : G 18 18 = 1 := by
    unfold G FGram
    rw [he,mul_one,mul_one,single hA hd]
  rw [trace_border 18 _ (show Sym G from gram_sym _ _ _),h1,h2,h3,mul_one,add_assoc] at hn
  exact hn

end Track175.ScalarBook
