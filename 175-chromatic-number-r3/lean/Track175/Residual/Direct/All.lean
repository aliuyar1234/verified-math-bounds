module

public import Track175.Residual.Direct.Range0000
public import Track175.Residual.Direct.Range0024
public import Track175.Residual.Direct.Range0048
public import Track175.Residual.Direct.Range0072
public import Track175.Residual.Direct.Range0096
public import Track175.Residual.Direct.Range0120
public import Track175.Residual.Direct.Range0144
public import Track175.Residual.Direct.Range0168
public import Track175.Residual.Direct.Range0192
public import Track175.Residual.Direct.Range0216
public import Track175.Residual.Direct.Range0240
public import Track175.Residual.Direct.Range0264
public import Track175.Residual.Direct.Range0288
public import Track175.Residual.Direct.Range0312
public import Track175.Residual.Direct.Range0336
public import Track175.Residual.Direct.Range0360
public import Track175.Residual.Direct.Range0384
public import Track175.Residual.Direct.Range0408
public import Track175.Residual.Direct.Range0432
public import Track175.Residual.Direct.Range0456
public import Track175.Residual.Direct.Range0480
public import Track175.Residual.Direct.Range0504
public import Track175.Residual.Direct.Range0528
public import Track175.Residual.Direct.Range0552
public import Track175.Residual.Direct.Range0576
public import Track175.Residual.Direct.Range0600
public import Track175.Residual.Direct.Range0624
public import Track175.Residual.Direct.Range0648
public import Track175.Residual.Direct.Range0672
public import Track175.Residual.Direct.Range0696
public import Track175.Residual.Direct.Range0720
public import Track175.Residual.Direct.Range0744
public import Track175.Residual.Direct.Range0768
public import Track175.Residual.Direct.Range0792
public import Track175.Residual.Direct.Range0816
public import Track175.Residual.Direct.Range0840
public import Track175.Residual.Direct.Range0864
public import Track175.Residual.Direct.Range0888
public import Track175.Residual.Direct.Range0912
public import Track175.Residual.Direct.Range0936
public import Track175.Residual.Direct.Range0960
public import Track175.Residual.Direct.Range0984
public import Track175.Residual.Direct.Range1008
public import Track175.Residual.Direct.Range1032
public import Track175.Residual.Direct.Range1056
public import Track175.Residual.Direct.Range1080
public import Track175.Residual.Direct.Range1104
public import Track175.Residual.Direct.Range1128
public import Track175.Residual.Direct.Range1152
public import Track175.Residual.Direct.Range1176

@[expose] public section

namespace Track175.Words
open Elimination
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem low_psd {l : ℕ} (h : l < 1200) : PSD (lowMatrix l) := by
  by_cases h0 : l < 24
  · exact of_range range0000 (by omega) h0
  by_cases h24 : l < 48
  · exact of_range range0024 (by omega) h24
  by_cases h48 : l < 72
  · exact of_range range0048 (by omega) h48
  by_cases h72 : l < 96
  · exact of_range range0072 (by omega) h72
  by_cases h96 : l < 120
  · exact of_range range0096 (by omega) h96
  by_cases h120 : l < 144
  · exact of_range range0120 (by omega) h120
  by_cases h144 : l < 168
  · exact of_range range0144 (by omega) h144
  by_cases h168 : l < 192
  · exact of_range range0168 (by omega) h168
  by_cases h192 : l < 216
  · exact of_range range0192 (by omega) h192
  by_cases h216 : l < 240
  · exact of_range range0216 (by omega) h216
  by_cases h240 : l < 264
  · exact of_range range0240 (by omega) h240
  by_cases h264 : l < 288
  · exact of_range range0264 (by omega) h264
  by_cases h288 : l < 312
  · exact of_range range0288 (by omega) h288
  by_cases h312 : l < 336
  · exact of_range range0312 (by omega) h312
  by_cases h336 : l < 360
  · exact of_range range0336 (by omega) h336
  by_cases h360 : l < 384
  · exact of_range range0360 (by omega) h360
  by_cases h384 : l < 408
  · exact of_range range0384 (by omega) h384
  by_cases h408 : l < 432
  · exact of_range range0408 (by omega) h408
  by_cases h432 : l < 456
  · exact of_range range0432 (by omega) h432
  by_cases h456 : l < 480
  · exact of_range range0456 (by omega) h456
  by_cases h480 : l < 504
  · exact of_range range0480 (by omega) h480
  by_cases h504 : l < 528
  · exact of_range range0504 (by omega) h504
  by_cases h528 : l < 552
  · exact of_range range0528 (by omega) h528
  by_cases h552 : l < 576
  · exact of_range range0552 (by omega) h552
  by_cases h576 : l < 600
  · exact of_range range0576 (by omega) h576
  by_cases h600 : l < 624
  · exact of_range range0600 (by omega) h600
  by_cases h624 : l < 648
  · exact of_range range0624 (by omega) h624
  by_cases h648 : l < 672
  · exact of_range range0648 (by omega) h648
  by_cases h672 : l < 696
  · exact of_range range0672 (by omega) h672
  by_cases h696 : l < 720
  · exact of_range range0696 (by omega) h696
  by_cases h720 : l < 744
  · exact of_range range0720 (by omega) h720
  by_cases h744 : l < 768
  · exact of_range range0744 (by omega) h744
  by_cases h768 : l < 792
  · exact of_range range0768 (by omega) h768
  by_cases h792 : l < 816
  · exact of_range range0792 (by omega) h792
  by_cases h816 : l < 840
  · exact of_range range0816 (by omega) h816
  by_cases h840 : l < 864
  · exact of_range range0840 (by omega) h840
  by_cases h864 : l < 888
  · exact of_range range0864 (by omega) h864
  by_cases h888 : l < 912
  · exact of_range range0888 (by omega) h888
  by_cases h912 : l < 936
  · exact of_range range0912 (by omega) h912
  by_cases h936 : l < 960
  · exact of_range range0936 (by omega) h936
  by_cases h960 : l < 984
  · exact of_range range0960 (by omega) h960
  by_cases h984 : l < 1008
  · exact of_range range0984 (by omega) h984
  by_cases h1008 : l < 1032
  · exact of_range range1008 (by omega) h1008
  by_cases h1032 : l < 1056
  · exact of_range range1032 (by omega) h1032
  by_cases h1056 : l < 1080
  · exact of_range range1056 (by omega) h1056
  by_cases h1080 : l < 1104
  · exact of_range range1080 (by omega) h1080
  by_cases h1104 : l < 1128
  · exact of_range range1104 (by omega) h1104
  by_cases h1128 : l < 1152
  · exact of_range range1128 (by omega) h1128
  by_cases h1152 : l < 1176
  · exact of_range range1152 (by omega) h1152
  by_cases h1176 : l < 1200
  · exact of_range range1176 (by omega) h1176
  omega

theorem high_psd (l : ℕ) : PSD (highMatrix l) := by
  have he : testRange highMatrix 0 2 = true := by decide +kernel
  have h := of_range he (l := l%2) (by omega) (by omega)
  simpa only [highMatrix, parityMatrix, Prefix.base, Nat.mod_mod] using h

end Track175.Words
