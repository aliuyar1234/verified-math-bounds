import CrossingVariants.Numeric
import CrossingVariants.Seeds

namespace CrossingVariants

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def rowAnchor (l : Line) (d : Q) := min d (optimum l.a l.b)

theorem sample_row {S l d D} (F : DrawingSemantics S) (line : Valid S l)
    (test : decide (0 < rowAnchor l d ∧ rowAnchor l d ≤ d ∧ 1/D ≤ anchored l.a l.b (rowAnchor l d)) = true) :
    CubicClaim S d D := by
  obtain ⟨hp,hu,h⟩ := of_decide_eq_true test
  exact anchored_rule F.sampling line hp hu h

theorem row_odd_5 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) :
    CubicClaim S 5 (6074999/100000) := by
  let out : Line := ⟨(246912099753/200000000000),(2571993/625000)⟩
  have h : Valid S out := certified_ordering (l := oddSeed) (p := (9/10))
    (t := 1) (h := 3) (k := 0) (j := 9) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 5) (D := (6074999/100000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_odd_6 {S B} (F : DrawingSemantics S) (cuts : BipartiteCuts F B) (seed : Valid B cutSeed) :
    CubicClaim S 6 54 := by
  intro n m X mem hn hm
  exact sample_row (d := 6) (D := 54) (l := (cutLine cutSeed)) F (fair_cut F cuts (seed)) (by decide +kernel) mem hn hm

theorem row_odd_10 {S B} (F : DrawingSemantics S) (FB : DrawingSemantics B) (cuts : BipartiteCuts F B) (seed : Valid B cutSeed) :
    CubicClaim S 10 (2277/50) := by
  let out : Line := ⟨(774643374211/200000000000),(6937680478039/500000000000)⟩
  have h : Valid B out := certified_ordering (l := cutSeed) (p := (647/1000))
    (t := 1) (h := 2) (k := 2) (j := 9) FB (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (2277/50)) (l := (cutLine out)) F (fair_cut F cuts (h)) (by decide +kernel) mem hn hm

theorem row_odd_20 {S B} (F : DrawingSemantics S) (FB : DrawingSemantics B) (cuts : BipartiteCuts F B) (seed : Valid B cutSeed) :
    CubicClaim S 20 (1016/25) := by
  let out : Line := ⟨(7431594514857/500000000000),(49706879201707/500000000000)⟩
  have h : Valid B out := certified_ordering (l := cutSeed) (p := (341/1000))
    (t := 1) (h := 2) (k := 9) (j := 19) FB (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 20) (D := (1016/25)) (l := (cutLine out)) F (fair_cut F cuts (h)) (by decide +kernel) mem hn hm

theorem row_odd_50 {S B} (F : DrawingSemantics S) (FB : DrawingSemantics B) (cuts : BipartiteCuts F B) (seed : Valid B cutSeed) :
    CubicClaim S 50 (3929/100) := by
  let out : Line := ⟨(95708306610451/1000000000000),(798650390883213/500000000000)⟩
  have h : Valid B out := certified_ordering (l := cutSeed) (p := (1377/10000))
    (t := 1) (h := 2) (k := 63) (j := 49) FB (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 50) (D := (3929/100)) (l := (cutLine out)) F (fair_cut F cuts (h)) (by decide +kernel) mem hn hm

theorem row_odd_100 {S B} (F : DrawingSemantics S) (FB : DrawingSemantics B) (cuts : BipartiteCuts F B) (seed : Valid B cutSeed) :
    CubicClaim S 100 (7813/200) := by
  let out : Line := ⟨(383999795038577/1000000000000),(12800235250107243/1000000000000)⟩
  have h : Valid B out := certified_ordering (l := cutSeed) (p := (6881/100000))
    (t := 1) (h := 2) (k := 255) (j := 99) FB (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (7813/200)) (l := (cutLine out)) F (fair_cut F cuts (h)) (by decide +kernel) mem hn hm

theorem row_odd_uncut_10 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) :
    CubicClaim S 10 (4803/100) := by
  let out : Line := ⟨(1715012929321/250000000000),(23889169344153/500000000000)⟩
  have h : Valid S out := certified_ordering (l := oddSeed) (p := (503/1000))
    (t := 1) (h := 3) (k := 4) (j := 19) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (4803/100)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_odd_uncut_100 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) :
    CubicClaim S 100 (22091/500) := by
  let out : Line := ⟨(679291124230281/1000000000000),(45295138449705483/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := oddSeed) (p := (1311/25000))
    (t := 1) (h := 3) (k := 452) (j := 199) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (22091/500)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_star_7 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) (cap : F.DegreeCap 2 4) :
    CubicClaim S 7 (4011/100) := by
  let out : Line := ⟨(1950766894059/500000000000),(18757695170129/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := starBase) (p := (767/1000))
    (t := 2) (h := 4) (k := 2) (j := 13) F (star_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 7) (D := (4011/100)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_star_10 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) (cap : F.DegreeCap 2 4) :
    CubicClaim S 10 (1913/50) := by
  let out : Line := ⟨(8289129150949/1000000000000),(14187968322239/250000000000)⟩
  have h : Valid S out := certified_ordering (l := starBase) (p := (1391/2500))
    (t := 2) (h := 4) (k := 5) (j := 19) F (star_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (1913/50)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_star_100 {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) (cap : F.DegreeCap 2 4) :
    CubicClaim S 100 (9049/250) := by
  let out : Line := ⟨(51819203011157/62500000000),(1382075833152969/25000000000)⟩
  have h : Valid S out := certified_ordering (l := starBase) (p := (5767/100000))
    (t := 2) (h := 4) (k := 552) (j := 199) F (star_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (9049/250)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_pair_9 {S} (F : DrawingSemantics S) (seed : Valid S pairSeed) :
    CubicClaim S 9 (33983/1000) := by
  let out : Line := ⟨(7183008876893/1000000000000),(43194957399117/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := pairSeed) (p := (189/250))
    (t := 4) (h := 5) (k := 4) (j := 18) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 9) (D := (33983/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_pair_10 {S} (F : DrawingSemantics S) (seed : Valid S pairSeed) :
    CubicClaim S 10 (33811/1000) := by
  let out : Line := ⟨(8882233229431/1000000000000),(59245342678909/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := pairSeed) (p := (137/200))
    (t := 4) (h := 5) (k := 5) (j := 19) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (33811/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_pair_100 {S} (F : DrawingSemantics S) (seed : Valid S pairSeed) :
    CubicClaim S 100 (32693/1000) := by
  let out : Line := ⟨(22942089441459/25000000000),(30589881904839717/500000000000)⟩
  have h : Valid S out := certified_ordering (l := pairSeed) (p := (7083/100000))
    (t := 4) (h := 5) (k := 611) (j := 199) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (32693/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_ang_17_4 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) :
    CubicClaim S (17/4) (903/50) := by
  intro n m X mem hn hm
  exact sample_row (d := (17/4)) (D := (903/50)) (l := angeliniBase) F (angelini_base F seed) (by decide +kernel) mem hn hm

theorem row_ang_28_5 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) :
    CubicClaim S (28/5) (17851/1000) := by
  let out : Line := ⟨(2701279213107/500000000000),(10207886347853/500000000000)⟩
  have h : Valid S out := certified_ordering (l := angeliniBase) (p := (3851/5000))
    (t := 3) (h := 3) (k := 3) (j := 11) F (angelini_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (28/5)) (D := (17851/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_ang_10 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) :
    CubicClaim S 10 (2146/125) := by
  let out : Line := ⟨(8828634715697/500000000000),(59160343278727/500000000000)⟩
  have h : Valid S out := certified_ordering (l := angeliniBase) (p := (4463/10000))
    (t := 3) (h := 3) (k := 11) (j := 20) F (angelini_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (2146/125)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_ang_100 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) :
    CubicClaim S 100 (16749/1000) := by
  let out : Line := ⟨(895902901983541/500000000000),(59735910474282903/500000000000)⟩
  have h : Valid S out := certified_ordering (l := angeliniBase) (p := (4513/100000))
    (t := 3) (h := 3) (k := 1194) (j := 199) F (angelini_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (16749/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_bi_75_16 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    CubicClaim S (75/16) (10299/625) := by
  intro n m X mem hn hm
  exact sample_row (d := (75/16)) (D := (10299/625)) (l := biBase) F (bi_base F seed cap) (by decide +kernel) mem hn hm

theorem row_bi_57_10 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    CubicClaim S (57/10) (82391/5000) := by
  let out : Line := ⟨(2957778532553/500000000000),(351249281553/15625000000)⟩
  have h : Valid S out := certified_ordering (l := biBase) (p := (20591/25000))
    (t := 4) (h := 4) (k := 0) (j := 11) F (bi_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (57/10)) (D := (82391/5000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_bi_10 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    CubicClaim S 10 (4009/250) := by
  let out : Line := ⟨(18931830036741/1000000000000),(25390932827511/200000000000)⟩
  have h : Valid S out := certified_ordering (l := biBase) (p := (2421/5000))
    (t := 4) (h := 4) (k := 12) (j := 20) F (bi_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (4009/250)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_bi_11 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    CubicClaim S 11 (1599/100) := by
  let out : Line := ⟨(23073902533431/1000000000000),(42643039536973/250000000000)⟩
  have h : Valid S out := certified_ordering (l := biBase) (p := (22063/50000))
    (t := 4) (h := 4) (k := 15) (j := 21) F (bi_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 11) (D := (1599/100)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_bi_100 {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    CubicClaim S 100 (15723/1000) := by
  let out : Line := ⟨(1908567311332111/1000000000000),(127251831683705529/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := biBase) (p := (24487/500000))
    (t := 4) (h := 4) (k := 1272) (j := 199) F (bi_base F seed cap) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (15723/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_tri_9_2 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    CubicClaim S (9/2) (19879/1000) := by
  intro n m X mem hn hm
  exact sample_row (d := (9/2)) (D := (19879/1000)) (l := (triBase (87/100))) F (tri_base F seed cap (by decide +kernel) (by decide +kernel)) (by decide +kernel) mem hn hm

theorem row_tri_6 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    CubicClaim S 6 (9797/500) := by
  let out : Line := ⟨(5584672643453/1000000000000),(899351317177/40000000000)⟩
  have h : Valid S out := certified_ordering (l := (triBase (43/50))) (p := (783/1000))
    (t := 3) (h := 4) (k := 3) (j := 12) F (tri_base F seed cap (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 6) (D := (9797/500)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_tri_10 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    CubicClaim S 10 (2366/125) := by
  let out : Line := ⟨(16058712740971/1000000000000),(107751441643151/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := (triBase (87/100))) (p := (4823/10000))
    (t := 3) (h := 4) (k := 10) (j := 20) F (tri_base F seed cap (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (2366/125)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_tri_replay_100 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4) :
    CubicClaim S 100 (369/20) := by
  let out : Line := ⟨(81344514584579/50000000000),(108484075604361549/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := (triBase (87/100))) (p := (4893/100000))
    (t := 3) (h := 4) (k := 1084) (j := 199) F (tri_base F seed cap (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (369/20)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_tri_100 {S} (F : DrawingSemantics S) (seed : Valid S triSeed) :
    CubicClaim S 100 (18369/1000) := by
  let out : Line := ⟨(1633339275539661/1000000000000),(108892406310514219/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := triSeed) (p := (40693/1000000))
    (t := 2) (h := 3) (k := 1088) (j := 199) F (seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (18369/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_sq_195_56 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    CubicClaim S (195/56) (18181/1000) := by
  intro n m X mem hn hm
  exact sample_row (d := (195/56)) (D := (18181/1000)) (l := squareBase) F (square_base F seed) (by decide +kernel) mem hn hm

theorem row_sq_1963_500 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    CubicClaim S (1963/500) (18179/1000) := by
  let out : Line := ⟨(254414748399/100000000000),(3329749851809/500000000000)⟩
  have h : Valid S out := certified_ordering (l := squareBase) (p := (557/625))
    (t := 2) (h := 3) (k := 0) (j := 7) F (square_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (1963/500)) (D := (18179/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_sq_23_5 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) (cap : DegreeCubeCap F 3 (190125/3136)) :
    CubicClaim S (23/5) (871/50) := by
  intro n m X mem hn hm
  exact sample_row (d := (23/5)) (D := (871/50)) (l := squareReplay) F (square_replay F seed cap) (by decide +kernel) mem hn hm

theorem row_sq_11_2 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    CubicClaim S (11/2) (17177/1000) := by
  let out : Line := ⟨(5519049964321/1000000000000),(10334257940199/500000000000)⟩
  have h : Valid S out := certified_ordering (l := squareBase) (p := (3313/5000))
    (t := 2) (h := 3) (k := 3) (j := 11) F (square_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (11/2)) (D := (17177/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_sq_10 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    CubicClaim S 10 (16277/1000) := by
  let out : Line := ⟨(18911275529353/1000000000000),(15959175466361/125000000000)⟩
  have h : Valid S out := certified_ordering (l := squareBase) (p := (47/125))
    (t := 2) (h := 3) (k := 12) (j := 20) F (square_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (16277/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_sq_100 {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) :
    CubicClaim S 100 (15797/1000) := by
  let out : Line := ⟨(1899802562225877/1000000000000),(126671527284486999/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := squareBase) (p := (189/5000))
    (t := 2) (h := 3) (k := 1266) (j := 199) F (square_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (15797/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_61_20 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S (61/20) (1395321/100000) := by
  intro n m X mem hn hm
  exact sample_row (d := (61/20)) (D := (1395321/100000)) (l := girthBase) F (girth_base F seed) (by decide +kernel) mem hn hm

theorem row_gi_899_250 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S (899/250) (697591/50000) := by
  let out : Line := ⟨(1391361687811/500000000000),(6673725296369/1000000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (4239/5000))
    (t := 2) (h := 3) (k := 1) (j := 7) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (899/250)) (D := (697591/50000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_21_5 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S (21/5) (2693/200) := by
  let out : Line := ⟨(4075103591013/1000000000000),(1451618485759/125000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (931/1250))
    (t := 2) (h := 3) (k := 2) (j := 8) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (21/5)) (D := (2693/200)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_112_25 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S (112/25) (13421/1000) := by
  let out : Line := ⟨(898018019357/200000000000),(1341557568279/100000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (3499/5000))
    (t := 2) (h := 3) (k := 2) (j := 8) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := (112/25)) (D := (13421/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_5 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S 5 (6569/500) := by
  let out : Line := ⟨(5805144237439/1000000000000),(4877686806433/250000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (12721/20000))
    (t := 2) (h := 3) (k := 3) (j := 10) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 5) (D := (6569/500)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_10 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S 10 (12401/1000) := by
  let out : Line := ⟨(12407162762437/500000000000),(33500254504037/200000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (16381/50000))
    (t := 2) (h := 3) (k := 16) (j := 20) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 10) (D := (12401/1000)) (l := out) F (h) (by decide +kernel) mem hn hm

theorem row_gi_100 {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) :
    CubicClaim S 100 (2417/200) := by
  let out : Line := ⟨(2483156504950911/1000000000000),(20695277157852147/125000000000)⟩
  have h : Valid S out := certified_ordering (l := girthBase) (p := (2047/62500))
    (t := 2) (h := 3) (k := 1655) (j := 199) F (girth_base F seed) (by decide +kernel)
  intro n m X mem hn hm
  exact sample_row (d := 100) (D := (2417/200)) (l := out) F (h) (by decide +kernel) mem hn hm

end CrossingVariants
