import CrossingVariants.Density
import CrossingVariants.QuarticDensity
namespace CrossingVariants

def incidenceCount (xs : List (Fin k × Fin k)) (e : Fin k) :=
  xs.countP (fun c => decide (c.1=e)) + xs.countP (fun c => decide (c.2=e))

/-- The drawing witnessing local planarity may differ from a minimum drawing.
The list permits repeated crossing pairs. Each crossing contributes twice. -/
structure LocalWitness (k : Nat) (m X : Q) where
  edges : Nat
  edgeCount : (edges : Q) = m
  points : List (Fin edges × Fin edges)
  minimum : X ≤ points.length
  cap : ∀ e, incidenceCount points e ≤ k

theorem local_handshake (xs : List (Fin k × Fin k)) :
    total (List.finRange k) (fun e => (incidenceCount xs e : Q)) = 2*(xs.length : Q) := by
  have one (i : Fin k) : total (List.finRange k) (fun e => oneIf (decide (i=e))) = 1 := by
    rw [indic_count]
    have H := one_mask_size k i
    rw [size_count] at H
    rw [show coordinate k (makeMask k fun j => decide (i=j)) = (fun j => decide (i=j)) from funext (coordinate_makeMask k _)] at H
    rw [H]; rfl
  induction xs with
  | nil => change total _ (fun _ => (0 : Q)) = 2*0; rw [total_const]; grind
  | cons c xs ih =>
    have inc (e) : (incidenceCount (c::xs) e : Q) = 1*(incidenceCount xs e : Q)+1*(oneIf (decide (c.1=e))+oneIf (decide (c.2=e))) := by
      unfold incidenceCount; simp only [List.countP_cons]
      cases decide (c.1=e) <;> cases decide (c.2=e) <;> simp [oneIf] <;> grind
    rw [total_congr _ (fun e _ => inc e),total_linear,ih]
    have add := total_linear (List.finRange k) 1 1 (fun e => oneIf (decide (c.1=e))) (fun e => oneIf (decide (c.2=e)))
    simp only [Rat.one_mul,one] at add; rw [add]; simp [List.length_cons]; grind

theorem LocalWitness.upper (W : LocalWitness k m X) : 2*X ≤ k*m := by
  have H := total_mono (List.finRange W.edges) (fun e _ => Rat.natCast_le_natCast.mpr (W.cap e))
  rw [local_handshake,total_const,List.length_finRange,W.edgeCount] at H
  have := W.minimum; grind

theorem mask_size_le (n) (s : Mask n) : size n s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => obtain ⟨b,t⟩ := s; have := ih t; cases b <;> simp [size] <;> omega

theorem small_order_edges {S n m X} (F : DrawingSemantics S) (mem : S n m X) (small : n < 2) : m=0 := by
  let P := F.presentation mem
  have dim : P.dimension < 2 := by
    have eq : (P.dimension : Q) = n := F.vertexCount mem
    exact_mod_cast (show (P.dimension : Q) < 2 by grind)
  have empty : P.edges = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro e he; have H := mask_size_le _ (P.endpoints e); rw [P.two e he] at H; omega)
  have em : (P.edges.length : Q) = m := F.edgeCount mem
  rw [empty] at em; exact em.symm

abbrev LocalSquare (S : DrawingClass) (start : Nat) (c : Q) := ∀ {n m X} {k : Nat},
  S n m X → start ≤ k → LocalWitness k m X → m^2 ≤ c*k*n^2

theorem local_square {S start c} (F : DrawingSemantics S) (row : SquareDensity S start c) (_hc : 0 ≤ c) :
    LocalSquare S start c := by
  intro n m X k mem hk W
  by_cases hn : 0 < n
  · exact row mem hn hk W.upper
  · have pn : 0 ≤ n := by rw [← F.vertexCount mem]; exact_mod_cast Nat.zero_le _
    have eq : n=0 := by grind
    have em := small_order_edges F mem (by grind)
    rw [em,eq]; grind

abbrev LocalCube (S : DrawingClass) (start : Nat) (c : Q) := ∀ {n m X} {k : Nat},
  S n m X → start ≤ k → LocalWitness k m X → m^3 ≤ c*k*n^3

theorem local_cube {S start c} (F : DrawingSemantics S) (row : CubeRootDensity S start c) :
    LocalCube S start c := by
  intro n m X k mem hk W
  by_cases hn : 0 < n
  · exact row mem hn hk W.upper
  · have pn : 0 ≤ n := by rw [← F.vertexCount mem]; exact_mod_cast Nat.zero_le _
    have eq : n=0 := by grind
    have em := small_order_edges F mem (by grind)
    rw [em,eq]; grind

abbrev SmallPlanarInput (S : DrawingClass) (locally : Nat → DrawingClass) (k : Nat) (u : Q) :=
  ∀ {n m X}, S n m X → 2 ≤ n → locally k n m X → X ≤ u*(n-2)

abbrev SmallPlanarConclusion (S : DrawingClass) (locally : Nat → DrawingClass) (k : Nat) (c : Q) :=
  ∀ {n m X}, S n m X → locally k n m X → m ≤ c*n

theorem local_small {S k u c} {locally : Nat → DrawingClass} (F : DrawingSemantics S) (pub : SmallPlanarInput S locally k u)
    (bound : LinearDensity S u c) (hu : 0≤u) (hc : 0≤c) : SmallPlanarConclusion S locally k c := by
  intro n m X mem W
  by_cases hn : 2 ≤ n
  · exact bound mem (by grind) (Rat.le_trans (pub mem hn W) (Rat.mul_le_mul_of_nonneg_left (by grind) hu))
  · have nn : 0≤n := by rw [← F.vertexCount mem]; exact_mod_cast Nat.zero_le _
    rw [small_order_edges F mem (by grind)]; exact Rat.mul_nonneg hc nn

theorem local_tri_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (33/5)) : SmallPlanarConclusion S locally 3 5.0774 :=
  local_small F pub (density_tri_bekos_3 F seed cap) (by decide +kernel) (by decide +kernel)

theorem local_tri_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (11/2)) : SmallPlanarConclusion S locally 3 4.778 :=
  local_small F pub (density_tri_goetze_3 F seed cap) (by decide +kernel) (by decide +kernel)

theorem local_sq_bekos_2 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 2 (10/3)) : SmallPlanarConclusion S locally 2 3.92781 :=
  local_small F pub (density_sq_bekos_2 F seed) (by decide +kernel) (by decide +kernel)

theorem local_sq_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) (cap : DegreeCubeCap F 3 (190125/3136))
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (33/5)) : SmallPlanarConclusion S locally 3 4.8624 :=
  local_small F pub (density_sq_bekos_3 F seed cap) (by decide +kernel) (by decide +kernel)

theorem local_sq_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) (cap : DegreeCubeCap F 3 (190125/3136))
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (11/2)) : SmallPlanarConclusion S locally 3 4.577 :=
  local_small F pub (density_sq_goetze_3 F seed cap) (by decide +kernel) (by decide +kernel)

theorem local_gi_bekos_2 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 2 (10/3)) : SmallPlanarConclusion S locally 2 3.59614 :=
  local_small F pub (density_gi_bekos_2 F seed) (by decide +kernel) (by decide +kernel)

theorem local_gi_bekos_3 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (33/5)) : SmallPlanarConclusion S locally 3 4.48 :=
  local_small F pub (density_gi_bekos_3 F seed) (by decide +kernel) (by decide +kernel)

theorem local_gi_goetze_3 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed)
    {locally : Nat → DrawingClass} (pub : SmallPlanarInput S locally 3 (11/2)) : SmallPlanarConclusion S locally 3 4.2 :=
  local_small F pub (density_gi_goetze_3 F seed) (by decide +kernel) (by decide +kernel)

theorem local_bi_4 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    LocalSquare S 4 8.2391 := local_square F (density_bi_4 F seed cap) (by decide +kernel)

theorem local_bi_1273 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    LocalSquare S 1273 7.8615 := local_square F (density_bi_1273 F seed cap) (by decide +kernel)

theorem local_tri_4 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    LocalSquare S 4 9.797 := local_square F (density_tri_4 F seed cap) (by decide +kernel)

theorem local_tri_1089 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) :
    LocalSquare S 1089 9.1845 := local_square F (density_tri_1089 F seed) (by decide +kernel)

theorem local_sq_4 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    LocalSquare S 4 8.5885 := local_square F (density_sq_4 F seed) (by decide +kernel)

theorem local_sq_1267 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    LocalSquare S 1267 7.8985 := local_square F (density_sq_1267 F seed) (by decide +kernel)

theorem local_gi_4 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    LocalSquare S 4 6.569 := local_square F (density_gi_4 F seed) (by decide +kernel)

theorem local_gi_1655 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    LocalSquare S 1655 6.0425 := local_square F (density_gi_1655 F seed) (by decide +kernel)

theorem local_quartic_80 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    LocalCube S 80 (395/2) := local_cube F (quartic_density_80 F G)

theorem local_quartic_165 {S} (F : DrawingSemantics S) (G : PathGeometry F) :
    LocalCube S 165 164 := local_cube F (quartic_density_165 F G)
end CrossingVariants
