import MinimumOverlap.Residuals.Full3.ZeroGridBlock0
import MinimumOverlap.Residuals.Full3.ZeroGridBlock1
import MinimumOverlap.Residuals.Full3.ZeroGridBlock2
import MinimumOverlap.Residuals.Full3.ZeroGridBlock3
import MinimumOverlap.Residuals.Full3.ZeroGridBlock4
import MinimumOverlap.Residuals.Full3.ZeroGridBlock5
import MinimumOverlap.Residuals.Full3.ZeroGridBlock6
import MinimumOverlap.Residuals.Full3.ZeroGridBlock7
import MinimumOverlap.Residuals.Full3.ZeroGridBlock8
import MinimumOverlap.Residuals.Full3.ZeroGridBlock9
import MinimumOverlap.Residuals.Full3.ZeroGridBlock10
import MinimumOverlap.Residuals.Full3.ZeroGridBlock11
import MinimumOverlap.Residuals.Full3.ZeroGridBlock12
import MinimumOverlap.Residuals.Full3.ZeroGridBlock13
import MinimumOverlap.Residuals.Full3.ZeroGridBlock14
import MinimumOverlap.Residuals.Full3.ZeroGridBlock15
import MinimumOverlap.Residuals.Full3.ZeroGridBlock16

namespace MinimumOverlap.Certificate.Source3
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def constantGridA : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0A gridSum24A) (Stats.add gridSum48A gridSum72A)) (Stats.add (Stats.add gridSum96A gridSum120A) (Stats.add gridSum144A gridSum168A))) (Stats.add (Stats.add (Stats.add gridSum192A gridSum216A) (Stats.add gridSum240A gridSum264A)) (Stats.add (Stats.add gridSum288A gridSum312A) (Stats.add gridSum336A (Stats.add gridSum360A gridSum384A)))))
theorem constantGridA_ok : segment (gridZeroTerm model cached false) 0 401=constantGridA :=
  (join_segment (join_segment (join_segment (join_segment gridSum0A_ok gridSum24A_ok) (join_segment gridSum48A_ok gridSum72A_ok)) (join_segment (join_segment gridSum96A_ok gridSum120A_ok) (join_segment gridSum144A_ok gridSum168A_ok))) (join_segment (join_segment (join_segment gridSum192A_ok gridSum216A_ok) (join_segment gridSum240A_ok gridSum264A_ok)) (join_segment (join_segment gridSum288A_ok gridSum312A_ok) (join_segment gridSum336A_ok (join_segment gridSum360A_ok gridSum384A_ok)))))

def constantGridB : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0B gridSum24B) (Stats.add gridSum48B gridSum72B)) (Stats.add (Stats.add gridSum96B gridSum120B) (Stats.add gridSum144B gridSum168B))) (Stats.add (Stats.add (Stats.add gridSum192B gridSum216B) (Stats.add gridSum240B gridSum264B)) (Stats.add (Stats.add gridSum288B gridSum312B) (Stats.add gridSum336B (Stats.add gridSum360B gridSum384B)))))
theorem constantGridB_ok : segment (gridZeroTerm model cached true) 0 401=constantGridB :=
  (join_segment (join_segment (join_segment (join_segment gridSum0B_ok gridSum24B_ok) (join_segment gridSum48B_ok gridSum72B_ok)) (join_segment (join_segment gridSum96B_ok gridSum120B_ok) (join_segment gridSum144B_ok gridSum168B_ok))) (join_segment (join_segment (join_segment gridSum192B_ok gridSum216B_ok) (join_segment gridSum240B_ok gridSum264B_ok)) (join_segment (join_segment gridSum288B_ok gridSum312B_ok) (join_segment gridSum336B_ok (join_segment gridSum360B_ok gridSum384B_ok)))))

end MinimumOverlap.Certificate.Source3
