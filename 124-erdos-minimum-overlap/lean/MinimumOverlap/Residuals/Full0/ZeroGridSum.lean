import MinimumOverlap.Residuals.Full0.ZeroGridBlock0
import MinimumOverlap.Residuals.Full0.ZeroGridBlock1
import MinimumOverlap.Residuals.Full0.ZeroGridBlock2
import MinimumOverlap.Residuals.Full0.ZeroGridBlock3
import MinimumOverlap.Residuals.Full0.ZeroGridBlock4
import MinimumOverlap.Residuals.Full0.ZeroGridBlock5
import MinimumOverlap.Residuals.Full0.ZeroGridBlock6
import MinimumOverlap.Residuals.Full0.ZeroGridBlock7
import MinimumOverlap.Residuals.Full0.ZeroGridBlock8
import MinimumOverlap.Residuals.Full0.ZeroGridBlock9
import MinimumOverlap.Residuals.Full0.ZeroGridBlock10
import MinimumOverlap.Residuals.Full0.ZeroGridBlock11
import MinimumOverlap.Residuals.Full0.ZeroGridBlock12
import MinimumOverlap.Residuals.Full0.ZeroGridBlock13
import MinimumOverlap.Residuals.Full0.ZeroGridBlock14
import MinimumOverlap.Residuals.Full0.ZeroGridBlock15
import MinimumOverlap.Residuals.Full0.ZeroGridBlock16
import MinimumOverlap.Residuals.Full0.ZeroGridBlock17
import MinimumOverlap.Residuals.Full0.ZeroGridBlock18
import MinimumOverlap.Residuals.Full0.ZeroGridBlock19
import MinimumOverlap.Residuals.Full0.ZeroGridBlock20

namespace MinimumOverlap.Certificate.Source0
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def constantGridA : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0A gridSum24A) (Stats.add gridSum48A (Stats.add gridSum72A gridSum96A))) (Stats.add (Stats.add gridSum120A gridSum144A) (Stats.add gridSum168A (Stats.add gridSum192A gridSum216A)))) (Stats.add (Stats.add (Stats.add gridSum240A gridSum264A) (Stats.add gridSum288A (Stats.add gridSum312A gridSum336A))) (Stats.add (Stats.add gridSum360A (Stats.add gridSum384A gridSum408A)) (Stats.add gridSum432A (Stats.add gridSum456A gridSum480A)))))
theorem constantGridA_ok : segment (gridZeroTerm model cached false) 0 501=constantGridA :=
  (join_segment (join_segment (join_segment (join_segment gridSum0A_ok gridSum24A_ok) (join_segment gridSum48A_ok (join_segment gridSum72A_ok gridSum96A_ok))) (join_segment (join_segment gridSum120A_ok gridSum144A_ok) (join_segment gridSum168A_ok (join_segment gridSum192A_ok gridSum216A_ok)))) (join_segment (join_segment (join_segment gridSum240A_ok gridSum264A_ok) (join_segment gridSum288A_ok (join_segment gridSum312A_ok gridSum336A_ok))) (join_segment (join_segment gridSum360A_ok (join_segment gridSum384A_ok gridSum408A_ok)) (join_segment gridSum432A_ok (join_segment gridSum456A_ok gridSum480A_ok)))))

def constantGridB : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0B gridSum24B) (Stats.add gridSum48B (Stats.add gridSum72B gridSum96B))) (Stats.add (Stats.add gridSum120B gridSum144B) (Stats.add gridSum168B (Stats.add gridSum192B gridSum216B)))) (Stats.add (Stats.add (Stats.add gridSum240B gridSum264B) (Stats.add gridSum288B (Stats.add gridSum312B gridSum336B))) (Stats.add (Stats.add gridSum360B (Stats.add gridSum384B gridSum408B)) (Stats.add gridSum432B (Stats.add gridSum456B gridSum480B)))))
theorem constantGridB_ok : segment (gridZeroTerm model cached true) 0 501=constantGridB :=
  (join_segment (join_segment (join_segment (join_segment gridSum0B_ok gridSum24B_ok) (join_segment gridSum48B_ok (join_segment gridSum72B_ok gridSum96B_ok))) (join_segment (join_segment gridSum120B_ok gridSum144B_ok) (join_segment gridSum168B_ok (join_segment gridSum192B_ok gridSum216B_ok)))) (join_segment (join_segment (join_segment gridSum240B_ok gridSum264B_ok) (join_segment gridSum288B_ok (join_segment gridSum312B_ok gridSum336B_ok))) (join_segment (join_segment gridSum360B_ok (join_segment gridSum384B_ok gridSum408B_ok)) (join_segment gridSum432B_ok (join_segment gridSum456B_ok gridSum480B_ok)))))

end MinimumOverlap.Certificate.Source0
