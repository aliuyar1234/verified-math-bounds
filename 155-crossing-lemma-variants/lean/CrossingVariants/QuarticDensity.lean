import CrossingVariants.QuarticRows
namespace CrossingVariants

abbrev CubeRootDensity (S : DrawingClass) (start : Nat) (s : Q) :=
  ∀ {n m X} {k : Nat}, S n m X → 0 < n → start ≤ k → 2*X ≤ k*m → m^3 ≤ s*k*n^3

theorem quartic_to_density {S d K C s} {start : Nat} (F : DrawingSemantics S) (row : QuarticPair S d K C)
    (test : decide (0 < d ∧ 0 < K ∧ 0 ≤ s ∧ 1 ≤ 2*K*s ∧ d^3 ≤ s*start) = true) :
    CubeRootDensity S start s := by
  intro n m X k mem hn hk upper
  obtain ⟨hd,hK,hs,coef,threshold⟩ := of_decide_eq_true test
  have hm : 0 ≤ m := by rw [← F.edgeCount mem]; exact_mod_cast Nat.zero_le _
  have n3 := Rat.pow_pos (n := 3) hn
  by_cases dense : d*n ≤ m
  · have mp := Rat.mul_pos hd hn
    have pos : 0<m := by grind
    have lower := Rat.mul_le_mul_of_nonneg_right (row mem hn dense).1 (Rat.le_of_lt n3)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n3)] at lower
    have l := Rat.mul_le_mul_of_nonneg_right upper (Rat.le_of_lt n3)
    have kn : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le _
    have c := Rat.mul_le_mul_of_nonneg_right coef (Rat.mul_nonneg (Rat.mul_nonneg kn hm) (Rat.le_of_lt n3))
    have den : 0 < 2*K*m := Rat.mul_pos (Rat.mul_pos (by decide +kernel) hK) pos
    apply Rat.le_of_mul_le_mul_right (c := 2*K*m) _ den; grind
  · have ck := Rat.le_trans threshold (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hk) hs)
    have H := Rat.mul_le_mul_of_nonneg_right ck (Rat.le_of_lt n3)
    have ab : m ≤ d*n := by grind
    have nn := Rat.mul_nonneg (Rat.le_of_lt hd) (Rat.le_of_lt hn)
    have first := Rat.mul_le_mul_of_nonneg_right ab hm
    have second := Rat.mul_le_mul_of_nonneg_left ab nn
    have third := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans first (by grind)) hm (b := d*n*(d*n))
    have last := Rat.mul_le_mul_of_nonneg_left ab (Rat.mul_nonneg nn nn)
    grind

theorem quartic_density_80 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    CubeRootDensity S 80 (395/2) := quartic_to_density F (quartic_25 F G) (by decide +kernel)

theorem quartic_density_165 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    CubeRootDensity S 165 164 := quartic_to_density F (quartic_30 F G) (by decide +kernel)

end CrossingVariants
