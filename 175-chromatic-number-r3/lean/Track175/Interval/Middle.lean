module

public import Track175.Interval.Reconstruct

@[expose] public section

namespace Track175.Interval.Grid
open Record
set_option maxHeartbeats 600000

theorem cover {u v : Table} {y : ℕ} (h₀ : Verified u 0 y) (h₁ : Verified v 1 y)
    (hy : Accurate y) (x : ℝ) (hx : 0 ≤ x) (hu : x < 13600) : 0 ≤ witness x := by
  let k := ⌊2*x⌋₊
  have ha : (k:ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hb : 2*x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k < 27200 := by exact_mod_cast (show (k:ℝ) < 27200 by linarith)
  have hl : (k:ℝ)/2 ≤ x := by linarith
  have hr : x ≤ (k:ℝ)/2+1/2 := by linarith
  rcases le_total (4*(x-k/2)) 1 with h|h
  · exact quarter h₀ hy hk hl hr (by push_cast; linarith) (by push_cast; linarith)
  · exact quarter h₁ hy hk hl hr (by push_cast; linarith) (by push_cast; linarith)

end Track175.Interval.Grid
