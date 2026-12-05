import CrossingVariants.Rows
namespace CrossingVariants

/-- Count both incidences in a witnessing drawing. Its crossing count may
exceed the minimum used in the lower bounds. -/
theorem local_crossing_upper (P : DrawingPresentation) (k : Nat)
    (cap : ∀ e ∈ P.edges, (P.edges.filter (P.crosses e)).length ≤ k)
    {x : Q} (minimum : x ≤ numberX P.crosses P.edges) : 2*x ≤ k*(P.edges.length : Q) := by
  have H := total_mono P.edges (fun e he => Rat.natCast_le_natCast.mpr (cap e he))
  rw [degree_handshake P.crosses P.loopless P.symmetric,total_const] at H; grind

def SquareDensity (S : DrawingClass) (start : Nat) (c : Q) :=
  ∀ {n m X} {k : Nat}, S n m X → 0 < n → start ≤ k → 2*X ≤ k*m → m^2 ≤ c*k*n^2

theorem square_density {S d D c} {start : Nat} (F : DrawingSemantics S) (row : CubicClaim S d D)
    (test : decide (0 < D ∧ 0 ≤ d ∧ D ≤ 2*c ∧ d^2 ≤ c*start) = true) : SquareDensity S start c := by
  intro n m X k mem hn hk upper
  obtain ⟨hd,dd,dc,threshold⟩ := of_decide_eq_true test
  have mn : 0 ≤ m := by rw [← F.edgeCount mem]; exact_mod_cast Nat.zero_le _
  have kn : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le _
  have nn := Rat.le_of_lt hn
  have n2 := Rat.pow_pos (n := 2) hn
  have ck : d^2 ≤ c*k := Rat.le_trans threshold (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hk) (by grind))
  by_cases hm : d*n ≤ m
  · have lower := Rat.mul_le_mul_of_nonneg_right (row mem hn hm) (Rat.le_of_lt n2)
    rw [Rat.div_mul_cancel (by grind)] at lower
    have inv := Rat.div_mul_cancel (a := 1) (show D ≠ 0 by grind)
    have low := Rat.mul_le_mul_of_nonneg_left lower (Rat.le_of_lt hd)
    by_cases zero : m=0
    · rw [zero]; have := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤c by grind) kn) (Rat.le_of_lt n2); grind
    · apply Rat.le_of_mul_le_mul_right (c := m) _ (by grind)
      have u := Rat.mul_le_mul_of_nonneg_right upper (Rat.mul_nonneg (Rat.le_of_lt hd) (Rat.le_of_lt n2))
      have c₁ := Rat.mul_le_mul_of_nonneg_right dc (Rat.mul_nonneg (Rat.mul_nonneg kn mn) (Rat.le_of_lt n2))
      have a : D*(1/D*m^3) = m^3 := by grind
      rw [a] at low; grind
  · have dn := Rat.mul_nonneg dd nn
    have H := Rat.mul_le_mul_of_nonneg_right (show m ≤ d*n by grind) mn
    have H' := Rat.mul_le_mul_of_nonneg_left (show m ≤ d*n by grind) dn
    have G := Rat.mul_le_mul_of_nonneg_right ck (Rat.le_of_lt n2); grind

def LinearDensity (S : DrawingClass) (u cap : Q) :=
  ∀ {n m X}, S n m X → 0 < n → X ≤ u*n → m ≤ cap*n

theorem cube_density {S d D u cap} (F : DrawingSemantics S) (row : CubicClaim S d D)
    (test : decide (0 < D ∧ 0 ≤ cap ∧ d ≤ cap ∧ u*D ≤ cap^3) = true) : LinearDensity S u cap := by
  intro n m X mem hn hu
  obtain ⟨hd,hc,dc,round⟩ := of_decide_eq_true test
  have lower := Rat.mul_le_mul_of_nonneg_right dc (Rat.le_of_lt hn)
  by_cases hm : d*n ≤ m
  · have n2 := Rat.pow_pos (n := 2) hn
    have low := Rat.mul_le_mul_of_nonneg_right (row mem hn hm) (Rat.le_of_lt n2)
    rw [Rat.div_mul_cancel (by grind)] at low
    have scaled := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt hd)
    have inv := Rat.div_mul_cancel (a := 1) (show D ≠ 0 by grind)
    have eq : D*(1/D*m^3) = m^3 := by grind
    rw [eq] at scaled
    have H := Rat.mul_le_mul_of_nonneg_right hu (Rat.mul_nonneg (Rat.le_of_lt hd) (Rat.le_of_lt n2))
    have R := Rat.mul_le_mul_of_nonneg_right round (Rat.pow_nonneg (n := 3) (Rat.le_of_lt hn))
    apply cube_order (by rw [← F.edgeCount mem]; exact_mod_cast Nat.zero_le _) (Rat.mul_nonneg hc (Rat.le_of_lt hn))
    grind
  · grind

theorem affine_density {S l u cap} (F : DrawingSemantics S) (line : Valid S l) (p : Q)
    (test : decide (0 < p ∧ p ≤ 1 ∧ 0 < l.a ∧ u+l.b/p^3 ≤ (l.a/p^2)*cap) = true) :
    LinearDensity S u cap := by
  intro n m X mem hn upper
  obtain ⟨hp,hu,ha,round⟩ := of_decide_eq_true test
  let C := F.sampling.chart mem
  have H := standard_vertex_sampling (D := C.drawing) (fun s => line (F.sampling.induced mem s)) hp hu
  rw [C.edges,C.vertices,C.crossings] at H
  have coeff := Rat.div_mul_cancel (a := l.a) (show p^2 ≠ 0 by have := Rat.pow_pos (n := 2) hp; grind)
  have pos : 0 < l.a/p^2 := by
    by_cases h : 0 < l.a/p^2
    · exact h
    · have h' := Rat.mul_le_mul_of_nonneg_right (show l.a/p^2 ≤ 0 by grind) (Rat.pow_nonneg (n := 2) (Rat.le_of_lt hp)); grind
  apply Rat.le_of_mul_le_mul_right (c := l.a/p^2) _ pos
  have R := Rat.mul_le_mul_of_nonneg_right round (Rat.le_of_lt hn); grind

theorem density_bi_4 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    SquareDensity S 4 8.2391 := square_density F (row_bi_57_10 F seed cap) (by decide +kernel)

theorem density_bi_1273 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    SquareDensity S 1273 7.8615 := square_density F (row_bi_100 F seed cap) (by decide +kernel)

theorem density_tri_4 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    SquareDensity S 4 9.797 := square_density F (row_tri_6 F seed cap) (by decide +kernel)

theorem density_tri_1089 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) :
    SquareDensity S 1089 9.1845 := square_density F (row_tri_100 F seed) (by decide +kernel)

theorem density_sq_4 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    SquareDensity S 4 8.5885 := square_density F (row_sq_11_2 F seed) (by decide +kernel)

theorem density_sq_1267 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    SquareDensity S 1267 7.8985 := square_density F (row_sq_100 F seed) (by decide +kernel)

theorem density_gi_4 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    SquareDensity S 4 6.569 := square_density F (row_gi_5 F seed) (by decide +kernel)

theorem density_gi_1655 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    SquareDensity S 1655 6.0425 := square_density F (row_gi_100 F seed) (by decide +kernel)

theorem density_tri_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    LinearDensity S (33/5) 5.0774 := affine_density F (tri_base (w := 0.849) F seed cap (by decide +kernel) (by decide +kernel)) 0.9191 (by decide +kernel)

theorem density_tri_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    LinearDensity S (11/2) 4.778 := affine_density F (tri_base (w := 0.849) F seed cap (by decide +kernel) (by decide +kernel)) 0.9767 (by decide +kernel)

theorem density_sq_bekos_2 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    LinearDensity S (10/3) 3.92781 := cube_density F (row_sq_1963_500 F seed) (by decide +kernel)

theorem density_sq_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) (cap : DegreeCubeCap F 3 (190125/3136)) :
    LinearDensity S (33/5) 4.8624 := affine_density F (square_replay F seed cap) 0.9512 (by decide +kernel)

theorem density_sq_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) (cap : DegreeCubeCap F 3 (190125/3136)) :
    LinearDensity S (11/2) 4.577 := affine_density F (square_replay F seed cap) 1 (by decide +kernel)

theorem density_gi_bekos_2 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    LinearDensity S (10/3) 3.59614 := cube_density F (row_gi_899_250 F seed) (by decide +kernel)

theorem density_gi_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    LinearDensity S (33/5) 4.48 := cube_density F (row_gi_112_25 F seed) (by decide +kernel)

theorem density_gi_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    LinearDensity S (11/2) 4.2 := cube_density F (row_gi_21_5 F seed) (by decide +kernel)
end CrossingVariants
