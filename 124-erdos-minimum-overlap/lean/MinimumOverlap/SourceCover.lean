import MinimumOverlap.Models.All
import MinimumOverlap.Conclusion

namespace MinimumOverlap.Certificate.R2

/-- The interval selected by the scalar certificate is covered by the corresponding source model. -/
theorem source_cover {h : ℝ} {P : Prop} (hl : 0 ≤ h) (hu : h ≤ 1)
    (leaf0 : (Source0.lo:ℝ) ≤ h → h ≤ Source0.hi → P)
    (leaf1 : (Source1.lo:ℝ) ≤ h → h ≤ Source1.hi → P)
    (leaf2 : (Source2.lo:ℝ) ≤ h → h ≤ Source2.hi → P)
    (leaf3 : (Source3.lo:ℝ) ≤ h → h ≤ Source3.hi → P)
    (leaf4 : (Source4.lo:ℝ) ≤ h → h ≤ Source4.hi → P)
    (leaf5 : (Source5.lo:ℝ) ≤ h → h ≤ Source5.hi → P)
    (leaf6 : (Source6.lo:ℝ) ≤ h → h ≤ Source6.hi → P)
    (leaf7 : (Source7.lo:ℝ) ≤ h → h ≤ Source7.hi → P)
    (leaf8 : (Source8.lo:ℝ) ≤ h → h ≤ Source8.hi → P)
    (leaf9 : (Source9.lo:ℝ) ≤ h → h ≤ Source9.hi → P)
    (leaf10 : (Source10.lo:ℝ) ≤ h → h ≤ Source10.hi → P)
    (leaf11 : (Source11.lo:ℝ) ≤ h → h ≤ Source11.hi → P)
    (leaf12 : (Source12.lo:ℝ) ≤ h → h ≤ Source12.hi → P)
    (leaf13 : (Source13.lo:ℝ) ≤ h → h ≤ Source13.hi → P)
    (leaf14 : (Source14.lo:ℝ) ≤ h → h ≤ Source14.hi → P)
    (leaf15 : (Source15.lo:ℝ) ≤ h → h ≤ Source15.hi → P)
    (leaf16 : (Source16.lo:ℝ) ≤ h → h ≤ Source16.hi → P)
    (leaf17 : (Source17.lo:ℝ) ≤ h → h ≤ Source17.hi → P)
    (leaf18 : (Source18.lo:ℝ) ≤ h → h ≤ Source18.hi → P) : P := by
  by_cases central : h ≤ (Source0.hi:ℝ)
  · exact leaf0 (by simpa only [Source0.lo,Rat.cast_zero] using hl) central
  have outside : (3:ℝ)/8000 ≤ h := by
    have H := le_of_not_ge central
    change ((3/8000:ℚ):ℝ) ≤ h at H
    push_cast at H; exact H
  obtain ⟨r, mem, lo, hi, _⟩ := outer_floor outside hu
  simp only [outer,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf1 lo hi
  · exact leaf2 lo hi
  · exact leaf3 lo hi
  · exact leaf4 lo hi
  · exact leaf5 lo hi
  · exact leaf6 lo hi
  · exact leaf7 lo hi
  · exact leaf8 lo hi
  · exact leaf9 lo hi
  · exact leaf10 lo hi
  · exact leaf11 lo hi
  · exact leaf12 lo hi
  · exact leaf13 lo hi
  · exact leaf14 lo hi
  · exact leaf15 lo hi
  · exact leaf16 lo hi
  · exact leaf17 lo hi
  · exact leaf18 lo hi

end MinimumOverlap.Certificate.R2
