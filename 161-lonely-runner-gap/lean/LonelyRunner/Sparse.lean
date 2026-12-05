import LonelyRunner.SparseAveraging
import LonelyRunner.TableProof
import LonelyRunner.SparseTables

open MeasureTheory

namespace LonelyRunner

private theorem table_bound (D : RadiusTable) (hv : D.Valid) {x L F c goal : ℚ}
    (hx : 0 < x) (hL : 0 < L) (hF : 1/(128*L) ≤ F) (hFc : F ≤ c*x^2)
    (hweight : (D.rows.map D.weight).sum = 1)
    (hr : ∀ i : D.Id, D.top (D.row i)*x < 2)
    (hc : ∀ t : ℝ, 0 ≤ t → mixtureSlope Finset.univ D.W D.A D.B t ≤ c*t)
    (hf : ∀ t : ℝ, (64-(L:ℝ))*x/2 ≤ t → mixtureSlope Finset.univ D.W D.A D.B t ≤ (F:ℝ)/(x:ℝ)^2*t)
    (hgoal : goal < D.gain - (D.mean*x^2/2 + c*x^2/64 + 31*F/64))
    (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (goal:ℝ) < volume.real (uncovered V ((x:ℝ)/(2*V.card))) := by
  have hw : ∑ i : D.Id, D.W i = 1 := by
    have H := (Fin.sum_univ_fun_getElem D.rows D.weight).trans hweight
    simpa only [Rat.cast_sum,Rat.cast_one,RadiusTable.W,RadiusTable.row] using congrArg (fun q : ℚ => (q:ℝ)) H
  have hrad (i : D.Id) (_ : i ∈ (Finset.univ : Finset D.Id)) : D.B i*x < 2 := by
    have H : ((D.top (D.row i)*x : ℚ) : ℝ) < ((2:ℚ):ℝ) := by exact_mod_cast hr i
    simpa [RadiusTable.B] using H
  have hF' : 1/(128*(L:ℝ)) ≤ F := by
    have H : ((1/(128*L):ℚ):ℝ) ≤ (F:ℝ) := by exact_mod_cast hF
    simpa using H
  have hFc' : (F:ℝ) ≤ (c:ℝ)*(x:ℝ)^2 := by
    have H : (F:ℝ) ≤ ((c*x^2:ℚ):ℝ) := by exact_mod_cast hFc
    simpa using H
  have H := sparse_average_bound Finset.univ D.W D.A D.B V hn hp hs
    (fun i _ => D.weight_nonneg i) (fun i _ => RadiusTable.base_ge_one hv i)
    (fun i _ => RadiusTable.base_le_top hv i) hw (by exact_mod_cast hx) (by exact_mod_cast hL)
    hF' hFc' hrad hc hf
  have hm : (∑ i : D.Id, D.W i*(D.A i*(D.B i-D.A i))) = D.mean := by
    have e := Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r*(D.base r*(D.top r-D.base r)))
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,RadiusTable.W,RadiusTable.A,RadiusTable.B,
      RadiusTable.mean,RadiusTable.row] using congrArg (fun q : ℚ => (q:ℝ)) e
  have hg : (∑ i : D.Id, D.W i*(1-D.A i/D.B i)) = D.gain := by
    have e := Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r*(1-D.base r/D.top r))
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,RadiusTable.W,
      RadiusTable.A,RadiusTable.B,RadiusTable.gain,RadiusTable.row] using congrArg (fun q : ℚ => (q:ℝ)) e
  rw [hm,hg] at H
  apply lt_of_lt_of_le _ H
  have h : (goal:ℝ) < ((D.gain - (D.mean*x^2/2 + c*x^2/64 + 31*F/64):ℚ):ℝ) := by exact_mod_cast hgoal
  push_cast at h; exact h

private theorem baseline_valid : baselineTable.Valid := by constructor <;> decide +kernel
private theorem enlarged_valid : enlargedTable.Valid := by constructor <;> decide +kernel

theorem sparse_baseline_mass (V : Finset ℕ) (hn : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (66830:ℝ)/10^6 < (volume (uncovered V (1/(2*V.card)))).toReal := by
  have H := table_bound baselineTable baseline_valid (x := 1) (L := 2) (F := 179/25000)
    (c := 80447/100000) (goal := 66830/10^6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun t ht => ?_) (fun t ht => ?_) (by decide +kernel) V hn hp hs
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow,Measure.real] using H
  · have K := baselineTable.slope_band baseline_valid (c := 80447/100000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) baselineClose_checked (by decide +kernel) t (by simpa using ht)
    exact K
  · have K := baselineTable.slope_band baseline_valid (c := 179/25000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) baselineFar_checked (by decide +kernel) t (by norm_num at ht ⊢; linarith)
    norm_num at K ⊢; exact K

theorem lonely_runner_sparse_measure (V : Finset ℕ) (hn : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (630289:ℝ)/10^7 < (volume (uncovered V (1/(2*V.card)))).toReal :=
  lt_trans (by norm_num) (sparse_baseline_mass V hn hp hs)

theorem sparse_enlarged_mass (V : Finset ℕ) (hn : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    (633:ℝ)/10^6 < (volume (uncovered V ((119018:ℝ)/(100000*2*V.card)))).toReal := by
  let x : ℚ := 119018/100000
  let F : ℚ := 81/12500
  have H := table_bound enlargedTable enlarged_valid (x := x) (L := 5/2) (F := F)
    (c := 83743/100000) (goal := 633/10^6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun t ht => ?_) (fun t ht => ?_) (by decide +kernel) V hn hp hs
  · have hk : (x:ℝ)/(2*V.card) = (119018:ℝ)/(100000*2*V.card) := by dsimp [x]; push_cast; ring
    rw [hk] at H
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Measure.real] using H
  · exact enlargedTable.slope_band enlarged_valid (c := 83743/100000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) enlargedClose_checked (by decide +kernel) t (by simpa using ht)
  · have K := enlargedTable.slope_band enlarged_valid (c := F/x^2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) enlargedFar_checked (by decide +kernel) t (by norm_num [x] at ht ⊢; linarith)
    simpa only [Rat.cast_div,Rat.cast_pow] using K

theorem lonely_runner_sparse_gap (V : Finset ℕ) (hn : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V) :
    ∃ t : ℝ, ∀ v ∈ V, (119018:ℝ)/(100000*2*V.card) < distZ (v*t) :=
  exists_time_of_positive_volume (lt_trans (by norm_num) (sparse_enlarged_mass V hn hp hs))

end LonelyRunner
