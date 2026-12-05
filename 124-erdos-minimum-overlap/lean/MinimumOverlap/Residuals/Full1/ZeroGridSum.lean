import MinimumOverlap.Residuals.Full1.ZeroGridBlock0
import MinimumOverlap.Residuals.Full1.ZeroGridBlock1
import MinimumOverlap.Residuals.Full1.ZeroGridBlock2
import MinimumOverlap.Residuals.Full1.ZeroGridBlock3
import MinimumOverlap.Residuals.Full1.ZeroGridBlock4
import MinimumOverlap.Residuals.Full1.ZeroGridBlock5
import MinimumOverlap.Residuals.Full1.ZeroGridBlock6
import MinimumOverlap.Residuals.Full1.ZeroGridBlock7
import MinimumOverlap.Residuals.Full1.ZeroGridBlock8
import MinimumOverlap.Residuals.Full1.ZeroGridBlock9
import MinimumOverlap.Residuals.Full1.ZeroGridBlock10
import MinimumOverlap.Residuals.Full1.ZeroGridBlock11
import MinimumOverlap.Residuals.Full1.ZeroGridBlock12
import MinimumOverlap.Residuals.Full1.ZeroGridBlock13
import MinimumOverlap.Residuals.Full1.ZeroGridBlock14
import MinimumOverlap.Residuals.Full1.ZeroGridBlock15

namespace MinimumOverlap.Certificate.Source1
open Forms Forms.CutPacking
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def constantGridA : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0A gridSum24A) (Stats.add gridSum48A gridSum72A)) (Stats.add (Stats.add gridSum96A gridSum120A) (Stats.add gridSum144A gridSum168A))) (Stats.add (Stats.add (Stats.add gridSum192A gridSum216A) (Stats.add gridSum240A gridSum264A)) (Stats.add (Stats.add gridSum288A gridSum312A) (Stats.add gridSum336A gridSum360A))))
theorem constantGridA_ok : segment (gridZeroTerm model cached false) 0 361=constantGridA :=
  (join_segment (join_segment (join_segment (join_segment gridSum0A_ok gridSum24A_ok) (join_segment gridSum48A_ok gridSum72A_ok)) (join_segment (join_segment gridSum96A_ok gridSum120A_ok) (join_segment gridSum144A_ok gridSum168A_ok))) (join_segment (join_segment (join_segment gridSum192A_ok gridSum216A_ok) (join_segment gridSum240A_ok gridSum264A_ok)) (join_segment (join_segment gridSum288A_ok gridSum312A_ok) (join_segment gridSum336A_ok gridSum360A_ok))))

def constantGridB : Stats := (Stats.add (Stats.add (Stats.add (Stats.add gridSum0B gridSum24B) (Stats.add gridSum48B gridSum72B)) (Stats.add (Stats.add gridSum96B gridSum120B) (Stats.add gridSum144B gridSum168B))) (Stats.add (Stats.add (Stats.add gridSum192B gridSum216B) (Stats.add gridSum240B gridSum264B)) (Stats.add (Stats.add gridSum288B gridSum312B) (Stats.add gridSum336B gridSum360B))))
theorem constantGridB_ok : segment (gridZeroTerm model cached true) 0 361=constantGridB :=
  (join_segment (join_segment (join_segment (join_segment gridSum0B_ok gridSum24B_ok) (join_segment gridSum48B_ok gridSum72B_ok)) (join_segment (join_segment gridSum96B_ok gridSum120B_ok) (join_segment gridSum144B_ok gridSum168B_ok))) (join_segment (join_segment (join_segment gridSum192B_ok gridSum216B_ok) (join_segment gridSum240B_ok gridSum264B_ok)) (join_segment (join_segment gridSum288B_ok gridSum312B_ok) (join_segment gridSum336B_ok gridSum360B_ok))))

end MinimumOverlap.Certificate.Source1
