module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def c0103 : List Link := [
  ⟨125, -765192627, 0⟩,
  ⟨140, 353292, 9890211719⟩,
  ⟨203, 107822250, 6953340416⟩,
  ⟨246, 232333, 7226363843⟩,
  ⟨250, 566228516, 7354803398⟩,
  ⟨281, 817518, 0⟩]

noncomputable def c0103Word : ℤ := weightedColumns% "31668,31668,-765192627;27693,31668,353292;6084,31668,107822250;-13223,31668,232333;-15207,31668,566228516;-31668,31668,817518"

theorem c0103Checked : Certified 78 203 c0103 c0103Word :=
  ⟨columns% "31668,31668,-765192627;27693,31668,353292;6084,31668,107822250;-13223,31668,232333;-15207,31668,566228516;-31668,31668,817518", by decide +kernel⟩

end Track175.Words.Data
