import DiffBases.Bernstein

namespace DiffBases.Poly

private theorem first_term (a : ℤ) (p : Coeffs) (θ : ℝ) :
    cosineSum θ 0 (a::p) = a + cosineSum θ 1 p := by simp [cosineSum]

inductive Cover
  | leaf
  | split (left right : Cover)

def Cover.test (p : Coeffs) (d l r : ℤ) : Cover → Bool
  | .leaf => validCell p l r d
  | .split a b => a.test p d l ((l+r)/2) && b.test p d ((l+r)/2) r

theorem Cover.sound (p : Coeffs) (d l r : ℤ) (c : Cover) (hd : 0 < (d : ℝ))
    (ok : c.test p d l r = true) {x : ℝ} (hl : (l : ℝ) ≤ d*x) (hr : d*x ≤ r) :
    0 ≤ eval x p := by
  induction c generalizing l r with
  | leaf => exact cell_nonneg ok hd hl hr
  | split a b ha hb =>
    simp only [Cover.test,Bool.and_eq_true] at ok
    obtain ⟨hlc,hrc⟩ := ok
    rcases le_total (d*x) (((l+r)/2 : ℤ) : ℝ) with h | h
    · exact ha _ _ hlc hl h
    · exact hb _ _ hrc h hr

def r3 : Coeffs := [19201008, 34570967, 24991406, 14039671, 5658440, 1295223, 0, 0, 114491, 66977, 0, 0, 20040, 14854, 0, 0, 8978, 11109, 5787, 1200]

private def r3_nonneg_cover : Cover :=
  (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) .leaf))

private theorem r3_nonneg_check :
    r3_nonneg_cover.test (expand [1] [0,1] r3) 1600 (-1600) (1600) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem r3_nonneg (θ : ℝ) : 0 ≤ cosineSum θ 0 r3 := by
  rw [cosineSum_eq]
  exact Cover.sound _ _ _ _ _ (by norm_num) r3_nonneg_check
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith [Real.cos_le_one θ])

def overlap1 : Coeffs := [622875, -498093, 0, 250756, 151730, 0, 0, 54933, 40909, 0, 0, 15038, 9628]

private def overlap1_nonneg_cover : Cover :=
  (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))

private theorem overlap1_nonneg_check :
    overlap1_nonneg_cover.test (expand [1] [0,1] overlap1) 1600 (-1600) (1600) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap1_nonneg (θ : ℝ) : 0 ≤ cosineSum θ 0 overlap1 := by
  rw [cosineSum_eq]
  exact Cover.sound _ _ _ _ _ (by norm_num) overlap1_nonneg_check
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith [Real.cos_le_one θ])

private def overlap1_majorizes_cover : Cover :=
  (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))

private theorem overlap1_majorizes_check :
    overlap1_majorizes_cover.test (expand [1] [0,1] ([-377125, -498093, 0, 250756, 151730, 0, 0, 54933, 40909, 0, 0, 15038, 9628] : Coeffs)) 1600 (-1600) (-224) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap1_majorizes (θ : ℝ) (hθ : Real.cos θ ≤ -7/50) : 1000000 ≤ cosineSum θ 0 overlap1 := by
  have h := Cover.sound _ _ _ _ _ (by norm_num) overlap1_majorizes_check (x := Real.cos θ)
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith)
  rw [← cosineSum_eq] at h
  rw [first_term] at h
  rw [overlap1,first_term]
  norm_num only [Int.cast_neg, Int.cast_ofNat] at h ⊢
  linarith

def overlap2 : Coeffs := [699615, -333246, 169910, 375370, 199630, 0, 0, 67506, 50088, 0, 0, 19004, 12510]

private def overlap2_nonneg_cover : Cover :=
  (.split .leaf (.split .leaf (.split (.split .leaf .leaf) .leaf)))

private theorem overlap2_nonneg_check :
    overlap2_nonneg_cover.test (expand [1] [0,1] overlap2) 1600 (-1600) (1600) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap2_nonneg (θ : ℝ) : 0 ≤ cosineSum θ 0 overlap2 := by
  rw [cosineSum_eq]
  exact Cover.sound _ _ _ _ _ (by norm_num) overlap2_nonneg_check
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith [Real.cos_le_one θ])

private def overlap2_majorizes_cover : Cover :=
  (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))

private theorem overlap2_majorizes_check :
    overlap2_majorizes_cover.test (expand [1] [0,1] ([-300385, -333246, 169910, 375370, 199630, 0, 0, 67506, 50088, 0, 0, 19004, 12510] : Coeffs)) 1600 (-1600) (-224) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap2_majorizes (θ : ℝ) (hθ : Real.cos θ ≤ -7/50) : 1000000 ≤ cosineSum θ 0 overlap2 := by
  have h := Cover.sound _ _ _ _ _ (by norm_num) overlap2_majorizes_check (x := Real.cos θ)
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith)
  rw [← cosineSum_eq] at h
  rw [first_term] at h
  rw [overlap2,first_term]
  norm_num only [Int.cast_neg, Int.cast_ofNat] at h ⊢
  linarith

def overlap3 : Coeffs := [11096809, 18118237, 12828900, 6608941, 1940908, 0, 0, 321412, 215104, 0, 0, 64805, 40105]

private def overlap3_nonneg_cover : Cover :=
  (.split .leaf (.split (.split (.split .leaf (.split (.split .leaf .leaf) .leaf)) .leaf) .leaf))

private theorem overlap3_nonneg_check :
    overlap3_nonneg_cover.test (expand [1] [0,1] overlap3) 1600 (-1600) (1600) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap3_nonneg (θ : ℝ) : 0 ≤ cosineSum θ 0 overlap3 := by
  rw [cosineSum_eq]
  exact Cover.sound _ _ _ _ _ (by norm_num) overlap3_nonneg_check
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith [Real.cos_le_one θ])

private def overlap3_majorizes_cover : Cover :=
  (.split (.split (.split (.split .leaf .leaf) .leaf) .leaf) (.split (.split .leaf .leaf) .leaf))

private theorem overlap3_majorizes_check :
    overlap3_majorizes_cover.test (expand [1] [0,1] ([10096809, 18118237, 12828900, 6608941, 1940908, 0, 0, 321412, 215104, 0, 0, 64805, 40105] : Coeffs)) 1600 (-1600) (-224) = true := by
  set_option maxRecDepth 8192 in
  set_option maxHeartbeats 0 in decide

theorem overlap3_majorizes (θ : ℝ) (hθ : Real.cos θ ≤ -7/50) : 1000000 ≤ cosineSum θ 0 overlap3 := by
  have h := Cover.sound _ _ _ _ _ (by norm_num) overlap3_majorizes_check (x := Real.cos θ)
    (by push_cast; linarith [Real.neg_one_le_cos θ]) (by push_cast; linarith)
  rw [← cosineSum_eq] at h
  rw [first_term] at h
  rw [overlap3,first_term]
  norm_num only [Int.cast_neg, Int.cast_ofNat] at h ⊢
  linarith

end DiffBases.Poly
