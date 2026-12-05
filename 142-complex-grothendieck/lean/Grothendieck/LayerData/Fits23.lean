import Grothendieck.LayerData.Bank23
import Grothendieck.FrozenTicks

namespace Grothendieck.Harmonic.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g00 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 0 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g01 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 16 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g02 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 32 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g03 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 48 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g04 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 64 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g05 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 80 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g06 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 96 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g07 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 112 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g08 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 128 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g09 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 144 16 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ticks23g10 : Checks (fitsLayerTick mildCov 173 (fetchLayer layerChunks23) Frozen.angular23) 160 13 := by
  intro i
  fin_cases i <;> decide +kernel

theorem layerFits23 : Checks (fitsLayerTick mildCov 173 (layerBank23).words Frozen.angular23) 0 173 :=
  (Checks.append ticks23g00 (Checks.append ticks23g01 (Checks.append ticks23g02 (Checks.append ticks23g03 (Checks.append ticks23g04 (Checks.append ticks23g05 (Checks.append ticks23g06 (Checks.append ticks23g07 (Checks.append ticks23g08 (Checks.append ticks23g09 ticks23g10))))))))))

end Grothendieck.Harmonic.Data
