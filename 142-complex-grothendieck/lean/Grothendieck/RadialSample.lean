import Grothendieck.RadialMoments
open Grothendieck.Radial
namespace Grothendieck.Radial.Sample
private def a : ℚ := 1001/1024
private def b : ℚ := 1025/1024
/-- Lower grid points before the outward enlargement. -/
def ticks : Array ℤ := #[607850559536332, -1836399332760431, 3394758922797442, -4884502017458102, 5924062660746890, -6220061743630211, 5600458783473775, -4021256542731461, 1555858526076154, 1625978214075615]
private def within (u : ℕ) : Bool := decide (
  let x := (ticks[u]?.getD 0 : ℚ)
  let c := amplitudeCenter a b u 3 32
  let e := amplitudeRadius a b u 3 32
  (x-1)/2^55 ≤ c-e ∧ c+e ≤ (x+2)/2^55)
set_option maxHeartbeats 0 in
private theorem checked : (List.range 10).all within = true := by decide +kernel

/-- Ten radial projections on bin 49 of the 96-bin grid, in units of 2⁻⁵⁵. -/
theorem ten_projections (u : ℕ) (hu : u < 10) :
    (((ticks[u]?.getD 0 : ℤ) : ℝ)-1)/2^55 ≤ amplitude (1001/1024) (1025/1024) u 3 ∧
    amplitude (1001/1024) (1025/1024) u 3 ≤ (((ticks[u]?.getD 0 : ℤ) : ℝ)+2)/2^55 := by
  have hc := List.all_eq_true.mp checked u (List.mem_range.mpr hu)
  have hh := of_decide_eq_true hc
  dsimp only at hh
  have hl : ((((ticks[u]?.getD 0 : ℤ) : ℝ)-1)/2^55) ≤
      (amplitudeCenter a b u 3 32 : ℝ)-(amplitudeRadius a b u 3 32 : ℝ) := by exact_mod_cast hh.1
  have hr : (amplitudeCenter a b u 3 32 : ℝ)+(amplitudeRadius a b u 3 32 : ℝ) ≤
      (((ticks[u]?.getD 0 : ℤ) : ℝ)+2)/2^55 := by exact_mod_cast hh.2
  have he := abs_le.mp (amplitude_enclosure (a:=a) (b:=b) (by decide +kernel)
    (by decide +kernel) u 3 32 (by decide +kernel))
  rw [← show (a : ℝ)=1001/1024 by norm_num [a], ← show (b : ℝ)=1025/1024 by norm_num [b]]
  constructor <;> linarith
end Grothendieck.Radial.Sample
