module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0107 : List Link := [
  ⟨547, 1146082, 0⟩,
  ⟨562, 976590, 9216017878⟩,
  ⟨625, -3570511639, 6895093484⟩,
  ⟨668, 2041184, 7421477970⟩,
  ⟨703, 785189908, 0⟩]

noncomputable def c0107Word : ℤ := weightedColumns% "97500,97500,1146082;80865,97500,976590;6084,97500,-3570511639;-49515,97500,2041184;-97500,97500,785189908"

theorem c0107Checked : Certified 78 625 c0107 c0107Word :=
  ⟨columns% "97500,97500,1146082;80865,97500,976590;6084,97500,-3570511639;-49515,97500,2041184;-97500,97500,785189908", by decide +kernel⟩

end Track175.Words.Data
