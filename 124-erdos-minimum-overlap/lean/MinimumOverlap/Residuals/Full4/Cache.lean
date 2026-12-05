import MinimumOverlap.Residuals.Full4.Steps0
import MinimumOverlap.Residuals.Full4.Steps1
import MinimumOverlap.Residuals.Full4.Steps2

namespace MinimumOverlap.Certificate.Source4
open Forms Forms.CutPacking GramRows
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem allWindows : consecutive (fun i => correctWindow model win i=true) 141 0 :=
  ⟨window0_ok, window1_ok, window2_ok, window3_ok, window4_ok, window5_ok, window6_ok, window7_ok, window8_ok, window9_ok, window10_ok, window11_ok, window12_ok, window13_ok, window14_ok, window15_ok, window16_ok, window17_ok, window18_ok, window19_ok, window20_ok, window21_ok, window22_ok, window23_ok, window24_ok, window25_ok, window26_ok, window27_ok, window28_ok, window29_ok, window30_ok, window31_ok, window32_ok, window33_ok, window34_ok, window35_ok, window36_ok, window37_ok, window38_ok, window39_ok, window40_ok, window41_ok, window42_ok, window43_ok, window44_ok, window45_ok, window46_ok, window47_ok, window48_ok, window49_ok, window50_ok, window51_ok, window52_ok, window53_ok, window54_ok, window55_ok, window56_ok, window57_ok, window58_ok, window59_ok, window60_ok, window61_ok, window62_ok, window63_ok, window64_ok, window65_ok, window66_ok, window67_ok, window68_ok, window69_ok, window70_ok, window71_ok, window72_ok, window73_ok, window74_ok, window75_ok, window76_ok, window77_ok, window78_ok, window79_ok, window80_ok, window81_ok, window82_ok, window83_ok, window84_ok, window85_ok, window86_ok, window87_ok, window88_ok, window89_ok, window90_ok, window91_ok, window92_ok, window93_ok, window94_ok, window95_ok, window96_ok, window97_ok, window98_ok, window99_ok, window100_ok, window101_ok, window102_ok, window103_ok, window104_ok, window105_ok, window106_ok, window107_ok, window108_ok, window109_ok, window110_ok, window111_ok, window112_ok, window113_ok, window114_ok, window115_ok, window116_ok, window117_ok, window118_ok, window119_ok, window120_ok, window121_ok, window122_ok, window123_ok, window124_ok, window125_ok, window126_ok, window127_ok, window128_ok, window129_ok, window130_ok, window131_ok, window132_ok, window133_ok, window134_ok, window135_ok, window136_ok, window137_ok, window138_ok, window139_ok, window140_ok, trivial⟩

def cached (b : Bool) (i : ℕ) : Stats := fromWindow 140 b (win b i) (lagAt model b i 0) (lagAt model b i 140)

theorem cached_ok (b : Bool) (i : ℕ) (hi : i≤model.n) : cached b i=gridInner model (model.n+3) i b := by
  rw [grid_window model (by decide +kernel),cached,checked_windows model win allWindows b i hi]
  rfl

end MinimumOverlap.Certificate.Source4
