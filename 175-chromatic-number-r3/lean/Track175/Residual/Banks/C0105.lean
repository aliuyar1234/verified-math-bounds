module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0105 : List Link := [
  ⟨297, 458499, 0⟩,
  ⟨312, 387338, 9403482948⟩,
  ⟨375, -438072366, 6907125832⟩,
  ⟨418, 351966, 7351942824⟩,
  ⟨453, 1043831, 0⟩]

noncomputable def c0105Word : ℤ := weightedColumns% "58500,58500,458499;49365,58500,387338;6084,58500,-438072366;-28015,58500,351966;-58500,58500,1043831"

theorem c0105Checked : Certified 78 375 c0105 c0105Word :=
  ⟨columns% "58500,58500,458499;49365,58500,387338;6084,58500,-438072366;-28015,58500,351966;-58500,58500,1043831", by decide +kernel⟩

end Track175.Words.Data
