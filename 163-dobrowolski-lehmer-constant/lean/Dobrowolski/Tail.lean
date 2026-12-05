import Dobrowolski.TailCell
import Dobrowolski.Medium

namespace Dobrowolski.PrimeCounting

open Real Certificates Polynomial OrbitDescent

private theorem log_17_20 : (-1625191/10000000) ≤ log ((17/20):ℝ) ∧ log ((17/20):ℝ) ≤ (-406297/2500000) := by
  have h := reduced_log_interval (x := (20/17)) (u := (20/17)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  rw [show ((17/20):ℝ)=((20/17):ℝ)⁻¹ by norm_num,log_inv]
  constructor <;> linarith only [h.1,h.2]

private theorem log_15281093_17974080 : (-811573/5000000) ≤ log ((15281093/17974080):ℝ) ∧ log ((15281093/17974080):ℝ) ≤ (-1623143/10000000) := by
  have h := reduced_log_interval (x := (17974080/15281093)) (u := (17974080/15281093)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  rw [show ((15281093/17974080):ℝ)=((17974080/15281093):ℝ)⁻¹ by norm_num,log_inv]
  constructor <;> linarith only [h.1,h.2]

private theorem log_5_4 : (1115717/5000000) ≤ log ((5/4):ℝ) ∧ log ((5/4):ℝ) ≤ (2231437/10000000) := by
  have h := reduced_log_interval (x := (5/4)) (u := (5/4)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_4494145_3594816 : (89313/400000) ≤ log ((4494145/3594816):ℝ) ∧ log ((4494145/3594816):ℝ) ≤ (558207/2500000) := by
  have h := reduced_log_interval (x := (4494145/3594816)) (u := (4494145/3594816)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_1382573_1000000 : (3239461/10000000) ≤ log ((1382573/1000000):ℝ) ∧ log ((1382573/1000000):ℝ) ≤ (404933/1250000) := by
  have h := reduced_log_interval (x := (1382573/1000000)) (u := (1382573/1000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_13833323_10000000 : (3244951/10000000) ≤ log ((13833323/10000000):ℝ) ∧ log ((13833323/10000000):ℝ) ≤ (1622477/5000000) := by
  have h := reduced_log_interval (x := (13833323/10000000)) (u := (13833323/10000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_6935513_5000000 : (327217/1000000) ≤ log ((6935513/5000000):ℝ) ∧ log ((6935513/5000000):ℝ) ≤ (3272173/10000000) := by
  have h := reduced_log_interval (x := (6935513/5000000)) (u := (6935513/5000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_7028757_5000000 : (1702859/5000000) ≤ log ((7028757/5000000):ℝ) ∧ log ((7028757/5000000):ℝ) ≤ (3405721/10000000) := by
  have h := reduced_log_interval (x := (7028757/5000000)) (u := (7028757/5000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_3613359_2500000 : (3683469/10000000) ≤ log ((3613359/2500000):ℝ) ∧ log ((3613359/2500000):ℝ) ≤ (230217/625000) := by
  have h := reduced_log_interval (x := (3613359/2500000)) (u := (3613359/2500000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_7229699_5000000 : (3687593/10000000) ≤ log ((7229699/5000000):ℝ) ∧ log ((7229699/5000000):ℝ) ≤ (921899/2500000) := by
  have h := reduced_log_interval (x := (7229699/5000000)) (u := (7229699/5000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_579563_400000 : (3708097/10000000) ≤ log ((579563/400000):ℝ) ∧ log ((579563/400000):ℝ) ≤ (37081/100000) := by
  have h := reduced_log_interval (x := (579563/400000)) (u := (579563/400000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_14637457_10000000 : (761997/2000000) ≤ log ((14637457/10000000):ℝ) ∧ log ((14637457/10000000):ℝ) ≤ (952497/2500000) := by
  have h := reduced_log_interval (x := (14637457/10000000)) (u := (14637457/10000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_14936701_10000000 : (4012361/10000000) ≤ log ((14936701/10000000):ℝ) ∧ log ((14936701/10000000):ℝ) ≤ (1003091/2500000) := by
  have h := reduced_log_interval (x := (14936701/10000000)) (u := (14936701/10000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_1523231_1000000 : (263021/625000) ≤ log ((1523231/1000000):ℝ) ∧ log ((1523231/1000000):ℝ) ≤ (4208339/10000000) := by
  have h := reduced_log_interval (x := (1523231/1000000)) (u := (1523231/1000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_3073043_2000000 : (4295209/10000000) ≤ log ((3073043/2000000):ℝ) ∧ log ((3073043/2000000):ℝ) ≤ (1073803/2500000) := by
  have h := reduced_log_interval (x := (3073043/2000000)) (u := (3073043/2000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_15617973_10000000 : (4458371/10000000) ≤ log ((15617973/10000000):ℝ) ∧ log ((15617973/10000000):ℝ) ≤ (2229187/5000000) := by
  have h := reduced_log_interval (x := (15617973/10000000)) (u := (15617973/10000000)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_15281093_8987040 : (2654163/5000000) ≤ log ((15281093/8987040):ℝ) ∧ log ((15281093/8987040):ℝ) ≤ (5308329/10000000) := by
  have h := reduced_log_interval (x := (15281093/8987040)) (u := (15281093/8987040)) (e := 0) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_4494145_1797408 : (9164297/10000000) ≤ log ((4494145/1797408):ℝ) ∧ log ((4494145/1797408):ℝ) ≤ (91643/100000) := by
  have h := reduced_log_interval (x := (4494145/1797408)) (u := (4494145/3594816)) (e := 1) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_768_125 : (9077379/5000000) ≤ log ((768/125):ℝ) ∧ log ((768/125):ℝ) ≤ (18154761/10000000) := by
  have h := reduced_log_interval (x := (768/125)) (u := (192/125)) (e := 2) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_154_25 : (9090383/5000000) ≤ log ((154/25):ℝ) ∧ log ((154/25):ℝ) ≤ (18180769/10000000) := by
  have h := reduced_log_interval (x := (154/25)) (u := (77/50)) (e := 2) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_156_25 : (91549/50000) ≤ log ((156/25):ℝ) ∧ log ((156/25):ℝ) ≤ (18309803/10000000) := by
  have h := reduced_log_interval (x := (156/25)) (u := (39/25)) (e := 2) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_133_20 : (18946167/10000000) ≤ log ((133/20):ℝ) ∧ log ((133/20):ℝ) ≤ (1894617/1000000) := by
  have h := reduced_log_interval (x := (133/20)) (u := (133/80)) (e := 2) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_9_1 : (5493061/2500000) ≤ log (9:ℝ) ∧ log (9:ℝ) ≤ (21972247/10000000) := by
  have h := reduced_log_interval (x := 9) (u := (9/8)) (e := 3) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private theorem log_10_1 : (23025849/10000000) ≤ log (10:ℝ) ∧ log (10:ℝ) ≤ (5756463/2500000) := by
  have h := reduced_log_interval (x := 10) (u := (5/4)) (e := 3) (k := 10)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

private noncomputable def band_0_0 : PrefixBand (768/125) (154/25) firstB where
  v := (1382573/1000000)
  D := (3721741/2500000)
  E := (1605691/1000000)
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_768_125.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_768_125.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_768_125.1]
  gain := by norm_num [firstB]; linarith only [log_768_125.2,log_17_20.1,log_1382573_1000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_768_125.1,log_17_20.2,log_1382573_1000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_768_125.1,log_15281093_8987040.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [firstB,inflation,startT]
    linarith only [log_154_25.1,log_15281093_8987040.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_0_1 : PrefixBand (768/125) (154/25) secondB where
  v := (3613359/2500000)
  D := (15586937/10000000)
  E := (16682879/10000000)
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_768_125.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_768_125.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_768_125.1]
  gain := by norm_num [secondB]; linarith only [log_768_125.2,log_5_4.1,log_3613359_2500000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_768_125.1,log_5_4.2,log_3613359_2500000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_768_125.1,log_4494145_1797408.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [secondB,inflation,startT]
    linarith only [log_154_25.1,log_4494145_1797408.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_0 : TailCell (768/125) (154/25) where
  first := band_0_0
  second := band_0_1
  log_mass := by norm_num [band_0_0,band_0_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_0_0,band_0_1,firstB,secondB,startT,inflation]

private noncomputable def band_1_0 : PrefixBand (154/25) (156/25) firstB where
  v := (13833323/10000000)
  D := (7448457/5000000)
  E := (125678/78125)
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_154_25.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_154_25.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_154_25.1]
  gain := by norm_num [firstB]; linarith only [log_154_25.2,log_17_20.1,log_13833323_10000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_154_25.1,log_17_20.2,log_13833323_10000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_154_25.1,log_15281093_8987040.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [firstB,inflation,startT]
    linarith only [log_156_25.1,log_15281093_8987040.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_1_1 : PrefixBand (154/25) (156/25) secondB where
  v := (7229699/5000000)
  D := (15594847/10000000)
  E := (2088091/1250000)
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_154_25.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_154_25.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_154_25.1]
  gain := by norm_num [secondB]; linarith only [log_154_25.2,log_5_4.1,log_7229699_5000000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_154_25.1,log_5_4.2,log_7229699_5000000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_154_25.1,log_4494145_1797408.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [secondB,inflation,startT]
    linarith only [log_156_25.1,log_4494145_1797408.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_1 : TailCell (154/25) (156/25) where
  first := band_1_0
  second := band_1_1
  log_mass := by norm_num [band_1_0,band_1_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_1_0,band_1_1,firstB,secondB,startT,inflation]

private noncomputable def band_2_0 : PrefixBand (156/25) (133/20) firstB where
  v := (6935513/5000000)
  D := (14946021/10000000)
  E := (4058089/2500000)
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_156_25.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_156_25.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_156_25.1]
  gain := by norm_num [firstB]; linarith only [log_156_25.2,log_17_20.1,log_6935513_5000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_156_25.1,log_17_20.2,log_6935513_5000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_156_25.1,log_15281093_8987040.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [firstB,inflation,startT]
    linarith only [log_133_20.1,log_15281093_8987040.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_2_1 : PrefixBand (156/25) (133/20) secondB where
  v := (579563/400000)
  D := (1563393/1000000)
  E := (16812201/10000000)
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_156_25.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_156_25.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_156_25.1]
  gain := by norm_num [secondB]; linarith only [log_156_25.2,log_5_4.1,log_579563_400000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_156_25.1,log_5_4.2,log_579563_400000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_156_25.1,log_4494145_1797408.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [secondB,inflation,startT]
    linarith only [log_133_20.1,log_4494145_1797408.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_2 : TailCell (156/25) (133/20) where
  first := band_2_0
  second := band_2_1
  log_mass := by norm_num [band_2_0,band_2_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_2_0,band_2_1,firstB,secondB,startT,inflation]

private noncomputable def band_3_0 : PrefixBand (133/20) 9 firstB where
  v := (7028757/5000000)
  D := (1897751/1250000)
  E := (16879899/10000000)
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_133_20.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_133_20.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_133_20.1]
  gain := by norm_num [firstB]; linarith only [log_133_20.2,log_17_20.1,log_7028757_5000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_133_20.1,log_17_20.2,log_7028757_5000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_133_20.1,log_15281093_8987040.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [firstB,inflation,startT]
    linarith only [log_9_1.1,log_15281093_8987040.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_3_1 : PrefixBand (133/20) 9 secondB where
  v := (14637457/10000000)
  D := (1977843/1250000)
  E := (865417/500000)
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_133_20.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_133_20.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_133_20.1]
  gain := by norm_num [secondB]; linarith only [log_133_20.2,log_5_4.1,log_14637457_10000000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_133_20.1,log_5_4.2,log_14637457_10000000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_133_20.1,log_4494145_1797408.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [secondB,inflation,startT]
    linarith only [log_9_1.1,log_4494145_1797408.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_3 : TailCell (133/20) 9 where
  first := band_3_0
  second := band_3_1
  log_mass := by norm_num [band_3_0,band_3_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_3_0,band_3_1,firstB,secondB,startT,inflation]

private noncomputable def band_4_0 : PrefixBand 9 10 firstB where
  v := (14936701/10000000)
  D := (16171213/10000000)
  E := (4271637/2500000)
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_9_1.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_9_1.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_9_1.1]
  gain := by norm_num [firstB]; linarith only [log_9_1.2,log_17_20.1,log_14936701_10000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_9_1.1,log_17_20.2,log_14936701_10000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_9_1.1,log_15281093_8987040.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [firstB,inflation,startT]
    linarith only [log_10_1.1,log_15281093_8987040.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_4_1 : PrefixBand 9 10 secondB where
  v := (3073043/2000000)
  D := (3326231/2000000)
  E := (8736073/5000000)
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_9_1.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_9_1.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_9_1.1]
  gain := by norm_num [secondB]; linarith only [log_9_1.2,log_5_4.1,log_3073043_2000000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_9_1.1,log_5_4.2,log_3073043_2000000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_9_1.1,log_4494145_1797408.2]
  mass := Or.inr ⟨by norm_num,by
    norm_num [secondB,inflation,startT]
    linarith only [log_10_1.1,log_4494145_1797408.2]⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_4 : TailCell 9 10 where
  first := band_4_0
  second := band_4_1
  log_mass := by norm_num [band_4_0,band_4_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_4_0,band_4_1,firstB,secondB,startT,inflation]

private noncomputable def band_5_0 : PrefixBand 10 0 firstB where
  v := (1523231/1000000)
  D := (16468329/10000000)
  E := 2
  v_pos := by norm_num
  v_bound := by norm_num [firstB]; linarith only [log_10_1.2,log_17_20.1]
  low_shift := by norm_num [firstB]; linarith only [log_10_1.1,log_17_20.2]
  cap := by norm_num [firstB,inflation,startT]; linarith only [log_15281093_17974080.2,log_10_1.1]
  gain := by norm_num [firstB]; linarith only [log_10_1.2,log_17_20.1,log_1523231_1000000.1]
  gain_shift := by norm_num [firstB]; linarith only [log_10_1.1,log_17_20.2,log_1523231_1000000.2]
  mass_shift := by norm_num [firstB,inflation,startT]; linarith only [log_10_1.1,log_15281093_8987040.2]
  mass := Or.inl ⟨rfl,le_refl _⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def band_5_1 : PrefixBand 10 0 secondB where
  v := (15617973/10000000)
  D := (3375799/2000000)
  E := 2
  v_pos := by norm_num
  v_bound := by norm_num [secondB]; linarith only [log_10_1.2,log_5_4.1]
  low_shift := by norm_num [secondB]; linarith only [log_10_1.1,log_5_4.2]
  cap := by norm_num [secondB,inflation,startT]; linarith only [log_4494145_3594816.2,log_10_1.1]
  gain := by norm_num [secondB]; linarith only [log_10_1.2,log_5_4.1,log_15617973_10000000.1]
  gain_shift := by norm_num [secondB]; linarith only [log_10_1.1,log_5_4.2,log_15617973_10000000.2]
  mass_shift := by norm_num [secondB,inflation,startT]; linarith only [log_10_1.1,log_4494145_1797408.2]
  mass := Or.inl ⟨rfl,le_refl _⟩
  D_pos := by norm_num
  E_pos := by norm_num

private noncomputable def tailCell_5 : TailCell 10 0 where
  first := band_5_0
  second := band_5_1
  log_mass := by norm_num [band_5_0,band_5_1,firstB,secondB,startT,inflation]
  margin := by norm_num [band_5_0,band_5_1,firstB,secondB,startT,inflation]

/-- The two requested bounds for every separated orbit above log degree 466. -/
theorem separated_bounds_tail {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) (hx : 466 ≤ log (minpoly ℤ z).natDegree) :
    Bounds (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  let L := log (mahlerMeasure (minpoly ℤ z))
  let y := log x
  have hM := one_le_measure (minpoly.ne_zero hi)
  have hL : 0 ≤ L := log_nonneg hM
  have hd (s t k : ℕ) (hst : s ≤ t) (hk : 0 < k) := two_step_determinant hi hz hs hst hk
  have H (l h : ℝ) (cell : TailCell l h) (hl : 3 ≤ l) (hly : l ≤ y) (hyh : h=0 ∨ y ≤ h) :=
    cell.bound hl hx hly hyh hL hd
  have hy : 6144/1000 ≤ y := (start_variables hx).1
  have ht : (66190/100000:ℝ) < (x/y)^3*L := by
    by_cases h0 : y ≤ (154/25)
    · exact H _ _ tailCell_0 (by norm_num) (by linarith only [hy]) (Or.inr h0)
    by_cases h1 : y ≤ (156/25)
    · exact H _ _ tailCell_1 (by norm_num) (by linarith only [h0]) (Or.inr h1)
    by_cases h2 : y ≤ (133/20)
    · exact H _ _ tailCell_2 (by norm_num) (by linarith only [h1]) (Or.inr h2)
    by_cases h3 : y ≤ 9
    · exact H _ _ tailCell_3 (by norm_num) (by linarith only [h2]) (Or.inr h3)
    by_cases h4 : y ≤ 10
    · exact H _ _ tailCell_4 (by norm_num) (by linarith only [h3]) (Or.inr h4)
    exact H _ _ tailCell_5 (by norm_num) (by linarith only [h4]) (Or.inl rfl)
  have hx₀ : 0 < x := by change 466 ≤ x at hx; linarith
  have hy₀ : 0 < y := by linarith
  have hpos : 0 < (y/x)^3 := pow_pos (div_pos hy₀ hx₀) _
  have h := mul_lt_mul_of_pos_right ht hpos
  have he : ((x/y)^3*L)*(y/x)^3 = L := by field_simp
  rw [he] at h
  change (66190/100000:ℝ)*profile (minpoly ℤ z).natDegree < L at h
  have hb : 0 ≤ profile (minpoly ℤ z).natDegree := hpos.le
  have hE := Real.add_one_le_exp L
  change _ ≤ exp (log (mahlerMeasure (minpoly ℤ z))) at hE
  rw [exp_log (zero_lt_one.trans_le hM)] at hE
  constructor <;> linarith

/-- The entire high-degree interval, including its unbounded tail. -/
theorem separated_bounds_from_eighty {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) (hx : 80 ≤ log (minpoly ℤ z).natDegree) :
    Bounds (minpoly ℤ z) := by
  rcases le_total (log (minpoly ℤ z).natDegree) 466 with hu | hl
  · exact separated_bounds_medium hi hz hs hx hu
  · exact separated_bounds_tail hi hz hs hl

end Dobrowolski.PrimeCounting
