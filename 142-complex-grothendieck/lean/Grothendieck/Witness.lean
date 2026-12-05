import Grothendieck.Comparison
import Grothendieck.Charge
import Grothendieck.KernelAnalytic
import Grothendieck.Mixture

namespace Grothendieck

namespace Witness

inductive Row where
  | helper (coeffs : Array ℚ)
  | cell (p q : ℚ) (negP negQ : Bool) (shifts : Array ℤ)

def Row.Valid : Row → Prop
  | .helper coeffs => ∑ j : Fin coeffs.size, |coeffs[j.val]| ≤ 1
  | .cell p q _ _ _ => 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1

instance (r : Row) : Decidable r.Valid := by cases r <;> unfold Row.Valid <;> infer_instance

private def pre (p : ℚ) (neg : Bool) (z : ℂ) : ℂ :=
  let v := z * (1-(p : ℂ)-p*(z*star z))
  if neg then -v else v

private theorem gram_pre {m n} {X : Fin m → Fin n → ℂ} (h : Gram X)
    (p : ℚ) (hp : 0 ≤ p) (hq : p ≤ 1) (neg : Bool) : Gram (fun i j => pre p neg (X i j)) := by
  have hh := h.preprocess (p : ℝ) (by exact_mod_cast hp) (by exact_mod_cast hq)
  cases neg
  · simpa only [pre, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_ratCast] using hh
  · simpa only [pre, ↓reduceIte, Complex.ofReal_ratCast] using hh.neg

noncomputable def Row.kernel : Row → ℂ → ℂ
  | .helper cs => gaussianRoundingKernel (fun z => ∑ j : Fin cs.size, (cs[j.val] : ℂ)*grade j.val z)
      id (fun p => Cell.unitPhase p.1)
  | .cell p q negP negQ shifts => gaussianRoundingKernel (pre p negP) (pre q negQ) (Cell.rule shifts)

theorem Row.kernel_valid (r : Row) (hr : r.Valid) : RoundingKernel r.kernel := by
  cases r with
  | helper cs =>
    apply gaussianRoundingKernel_valid
    · exact Cell.unitPhase_measurable.comp measurable_fst
    · exact fun p => (Cell.unitPhase_norm p.1).le
    · intro m n X hX
      have hbudget : ∑ j : Fin cs.size, |(cs[j.val] : ℝ)| ≤ 1 := by exact_mod_cast hr
      simpa only [Complex.ofReal_ratCast] using hX.polynomial (fun j : Fin cs.size => (cs[j.val] : ℝ)) hbudget
    · exact fun _ h => h
  | cell p q negP negQ shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    exact gaussianRoundingKernel_valid _ _ _ (Cell.rule_measurable shifts) (fun x => (Cell.rule_norm _ x).le)
      (fun _ h => gram_pre h p hp hp' negP) (fun _ h => gram_pre h q hq hq' negQ)

private def row1 : Row := .helper #[
    0, (-40817101057 / 50000000000), (9182898943 / 50000000000)]

private def row2 : Row := .cell (114 / 125) (3 / 250) false false #[
    792, 2376, 3961, 5545, 7131, 8717, 10305, 11893, 13482, 15074, 16666, 18260, 19856, 21454,
    23054, 24655, 26259, 27866, 29474, 31085, 32697, 34313, 35931, 37551, 39175, 40801, 42429,
    44061, 45695, 47333, 48973, 50617, 52265, 53916, 55571, 57231, 58894, 60563, 62237, 63915,
    65599, 67289, 68986, 70689, 72399, 74117, 75843, 77577, 79320, 81072, 82833, 84605, 86388,
    88182, 89987, 91804, 93633, 95475, 97329, 99197, 101079, 102974, 104883, 106805, 108742,
    110692, 112656, 114633, 116623, 118626, 120640, 122665, 124701, 126745, 128798, 130858,
    132923, 134991, 137062, 139133, 141202, 143266, 145325, 147375, 149413, 151438, 153446,
    155434, 157401, 159343, 161259, 163144, 164997, 166816, 168598, 170341, 172044, 173706,
    175324, 176898, 178428, 179913, 181353, 182749, 184101, 185410, 186677, 187904, 189092,
    190243, 191358, 192440, 193491, 194513, 195507, 196476, 197423, 198349, 199255, 200144,
    201017, 201877, 202725, 203563, 204392, 205214, 206031, 206846, 207659, 208475, 209294,
    210121, 210957, 211806, 212670, 213553, 214460, 215392, 216354, 217350, 218381, 219452,
    220565, 221723, 222928, 224181, 225485, 226838, 228242, 229695, 231196, 232742, 234331,
    235961, 237625, 239320, 241040, 242780, 244533, 246293, 248054, 249809, 251551, 253273,
    254969, 256633, 258259, 259842, 261376, 262858, 264284, 265650, 266954, 268195, 269369,
    270479, 271522, 272500, 273414, 274263, 275051, 275777, 276447, 277059, 277618, 278125,
    278582, 278994, 279359, 279682, 279964, 280207, 280413, 280582, 280717, 280819, 280888,
    280925, 280933, 280909, 280857, 280775, 280664, 280525, 280358, 280162, 279939, 279688,
    279408, 279101, 278767, 278404, 278013, 277595, 277148, 276674, 276172, 275641, 275082,
    274495, 273880, 273236, 272564, 271864, 271135, 270377, 269590, 268775, 267931, 267058,
    266155, 265224, 264264, 263274, 262255, 261207, 260129, 259021, 257885, 256718, 255521,
    254295, 253039, 251752, 250435, 249088, 247711, 246303, 244865, 243397, 241897, 240367,
    238806, 237214, 235591, 233936, 232251, 230535, 228786, 227007, 225195, 223352, 221477,
    219570, 217631, 215660, 213657, 211621, 209553, 207453, 205319, 203153, 200955, 198723,
    196458, 194160, 191829, 189464, 187066, 184635, 182169, 179670, 177136, 174570, 171968,
    169333, 166663, 163958, 161219, 158446, 155637, 152794, 149916, 147002, 144053, 141068,
    138049, 134994, 131903, 128776, 125613, 122414, 119179, 115908, 112600, 109256, 105876,
    102458, 99004, 95512, 91984, 88418, 84815, 81175, 77497, 73781, 70028, 66236, 62407, 58539,
    54633, 50689, 46706, 42685, 38625, 34526, 30388, 26211, 21995, 17740, 13445, 9110, 4736, 322,
    -4132, -8626, -13160, -17734, -22349, -27004, -31700, -36437, -41214, -46033, -50892, -55793,
    -60735, -65718, -70744, -75810, -80920, -86070, -91263, -96497, -101775, -107094, -112456,
    -117861, -123309, -128799, -134333, -139909, -145529, -151192, -156899, -162649, -168443,
    -174281, -180163, -186089, -192059, -198073, -204132, -210236, -216384, -222577, -228815,
    -235098, -241426, -247799, -254218, -260682, -267192, -273748]

private def row3 : Row := .cell (114 / 125) (3 / 250) false false #[
    790, 2372, 3954, 5535, 7115, 8694, 10272, 11849, 13423, 14997, 16569, 18139, 19708, 21275,
    22841, 24406, 25969, 27531, 29093, 30655, 32216, 33778, 35341, 36905, 38471, 40038, 41609,
    43181, 44758, 46338, 47923, 49513, 51107, 52708, 54314, 55928, 57547, 59173, 60807, 62449,
    64098, 65755, 67420, 69093, 70775, 72464, 74162, 75867, 77581, 79302, 81031, 82767, 84509,
    86259, 88016, 89778, 91546, 93320, 95098, 96882, 98669, 100461, 102256, 104054, 105854,
    107658, 109462, 111269, 113077, 114886, 116696, 118508, 120319, 122131, 123944, 125756,
    127570, 129384, 131200, 133016, 134833, 136653, 138473, 140297, 142123, 143952, 145784,
    147620, 149460, 151304, 153152, 155004, 156860, 158720, 160583, 162448, 164315, 166183,
    168051, 169916, 171778, 173635, 175484, 177323, 179150, 180962, 182756, 184530, 186281,
    188006, 189701, 191365, 192995, 194588, 196142, 197656, 199127, 200554, 201937, 203275,
    204568, 205816, 207022, 208185, 209308, 210393, 211444, 212463, 213455, 214422, 215371,
    216306, 217230, 218151, 219072, 219999, 220939, 221895, 222873, 223879, 224917, 225991,
    227105, 228263, 229467, 230720, 232024, 233379, 234786, 236244, 237752, 239308, 240908,
    242550, 244229, 245940, 247678, 249435, 251208, 252987, 254767, 256540, 258299, 260038,
    261749, 263425, 265062, 266652, 268192, 269675, 271099, 272460, 273755, 274983, 276143,
    277231, 278251, 279201, 280082, 280896, 281644, 282328, 282950, 283513, 284018, 284470,
    284868, 285217, 285518, 285773, 285986, 286156, 286287, 286379, 286435, 286456, 286442,
    286394, 286314, 286201, 286057, 285882, 285677, 285441, 285175, 284879, 284553, 284197,
    283812, 283396, 282952, 282477, 281973, 281439, 280875, 280281, 279657, 279003, 278319,
    277605, 276861, 276086, 275281, 274445, 273579, 272683, 271755, 270796, 269807, 268787,
    267736, 266653, 265540, 264395, 263219, 262011, 260772, 259501, 258198, 256863, 255497,
    254098, 252668, 251205, 249710, 248182, 246622, 245029, 243403, 241745, 240054, 238330,
    236573, 234782, 232959, 231101, 229211, 227287, 225329, 223337, 221311, 219251, 217157,
    215029, 212867, 210669, 208438, 206172, 203870, 201534, 199163, 196757, 194316, 191839,
    189326, 186778, 184195, 181575, 178920, 176228, 173500, 170736, 167936, 165099, 162226,
    159315, 156368, 153384, 150363, 147304, 144208, 141074, 137903, 134694, 131447, 128163,
    124840, 121479, 118079, 114641, 111165, 107650, 104096, 100503, 96871, 93199, 89489, 85738,
    81949, 78120, 74250, 70341, 66392, 62402, 58372, 54302, 50191, 46040, 41847, 37613, 33339,
    29024, 24666, 20268, 15828, 11346, 6822, 2256, -2352, -7002, -11695, -16429, -21207, -26027,
    -30890, -35796, -40746, -45739, -50775, -55854, -60977, -66144, -71355, -76610, -81909,
    -87252, -92640, -98072, -103548, -109070, -114637, -120249, -125905, -131607, -137355,
    -143148, -148987, -154871, -160802, -166778, -172801, -178870, -184986, -191148, -197357,
    -203612, -209915, -216265, -222662, -229106, -235598, -242137, -248725, -255360, -262043,
    -268774, -275553, -282381, -289258, -296183, -303157, -310179, -317250, -324372]

private def row4 : Row := .cell (3 / 40) (1 / 40) false true #[
    36, 108, 180, 253, 325, 398, 470, 543, 616, 690, 763, 837, 911, 985, 1059, 1133, 1207, 1281,
    1354, 1428, 1500, 1573, 1644, 1714, 1784, 1853, 1920, 1986, 2051, 2114, 2176, 2235, 2292,
    2347, 2401, 2451, 2500, 2546, 2589, 2630, 2668, 2703, 2735, 2765, 2791, 2815, 2836, 2854,
    2868, 2880, 2889, 2895, 2898, 2897, 2894, 2888, 2878, 2866, 2850, 2832, 2810, 2785, 2757,
    2725, 2691, 2653, 2611, 2566, 2517, 2465, 2409, 2349, 2284, 2216, 2144, 2067, 1986, 1899,
    1807, 1711, 1610, 1502, 1390, 1271, 1147, 1015, 879, 735, 585, 428, 264, 94, -84, -269, -461,
    -660, -867, -1080, -1300, -1528, -1763, -2003, -2251, -2505, -2765, -3032, -3304, -3581,
    -3865, -4153, -4446, -4745, -5049, -5357, -5671, -5990, -6314, -6644, -6980, -7324, -7674,
    -8033, -8401, -8779, -9169, -9572, -9990, -10423, -10875, -11346, -11840, -12358, -12902,
    -13475, -14080, -14718, -15392, -16105, -16859, -17657, -18500, -19390, -20331, -21323,
    -22367, -23466, -24619, -25828, -27093, -28414, -29790, -31222, -32707, -34245, -35835,
    -37473, -39158, -40888, -42660, -44472, -46319, -48200, -50113, -52052, -54017, -56005,
    -58013, -60039, -62080, -64135, -66203, -68281, -70371, -72470, -74577, -76695, -78821,
    -80956, -83102, -85259, -87427, -89607, -91802, -94011, -96237, -98480, -100741, -103022,
    -105325, -107649, -109996, -112368, -114765, -117187, -119636, -122113, -124618, -127151,
    -129713, -132305, -134927, -137579, -140262, -142975, -145720, -148496, -151304, -154144,
    -157016, -159920, -162856, -165825, -168827, -171861, -174928, -178028, -181162, -184329,
    -187529, -190763, -194030, -197332, -200667, -204036, -207440, -210878, -214351, -217858,
    -221400, -224977, -228589, -232236, -235918, -239636, -243390, -247179, -251004, -254865,
    -258762, -262695, -266665, -270671, -274714, -278794, -282910, -287063, -291255, -295483,
    -299748, -304052, -308392, -312772, -317188, -321644, -326137, -330669, -335239, -339848,
    -344496, -349183, -353910, -358675, -363480, -368324, -373209, -378133, -383097, -388101,
    -393146, -398231, -403357, -408523, -413730, -418978, -424268, -429598, -434970, -440384,
    -445839, -451337, -456876, -462458, -468081, -473748, -479457, -485208, -491003, -496840,
    -502721, -508646, -514613, -520624, -526679, -532779, -538922, -545109, -551341, -557617,
    -563938, -570303, -576714, -583170, -589671, -596218, -602810, -609447, -616131, -622860,
    -629636, -636458, -643327, -650242, -657204, -664212, -671268, -678371, -685522, -692719,
    -699965, -707258, -714599, -721989, -729426, -736912, -744446, -752029, -759661, -767342,
    -775072, -782852, -790681, -798559, -806487, -814465, -822493, -830571, -838700, -846879,
    -855108, -863389, -871720, -880102, -888536, -897021, -905558, -914146, -922786, -931478,
    -940223, -949019, -957868, -966769, -975723, -984730, -993790, -1002903, -1012070, -1021290,
    -1030564, -1039892, -1049273, -1058708, -1068198, -1077742, -1087341, -1096994, -1106702,
    -1116465, -1126283, -1136157, -1146085, -1156070, -1166110, -1176206, -1186358, -1196566,
    -1206831, -1217152, -1227530, -1237964, -1248455, -1259004, -1269610, -1280272]

private def row5 : Row := .helper #[
    (15 / 16), 0, 0, 0, 0, 0, 0, 0, (-1 / 16)]

private def row6 : Row := .helper #[
    0, (-3 / 4), 0, (-1 / 4)]

private def rows : Fin 6 → Row := ![row1, row2, row3, row4, row5, row6]

private def prices : Fin 6 → ℚ := ![220340747, 359653641740, 475797875439, 163940936912, 183232286, 203972876]

private def weight (j : Fin 6) : ℚ := prices j / 1000000000000

private theorem budget (j : Fin 6) : (rows j).Valid := by
  fin_cases j <;> decide +kernel

private theorem mass : ∑ j, weight j = 1 := by decide +kernel

private theorem positive (j : Fin 6) : 0 ≤ weight j := by
  fin_cases j <;> decide +kernel

noncomputable def sixRowKernel (z : ℂ) : ℂ := ∑ j, (weight j : ℂ)*(rows j).kernel z

theorem sixRowKernel_valid : RoundingKernel sixRowKernel := by
  have hh : RoundingKernel (fun z => ∑ j : Fin 6, ((weight j : ℝ) : ℂ)*(rows j).kernel z) :=
    RoundingKernel.mixture (fun j => (rows j).kernel) (fun j => (weight j : ℝ))
    (fun j => by exact_mod_cast positive j) (by exact_mod_cast mass)
    (fun j => (rows j).kernel_valid (budget j))
  intro m n M X hX S hS
  simpa only [sixRowKernel, Complex.ofReal_ratCast] using hh M X hX S hS

private theorem pre_charge (p : ℚ) (neg : Bool) (a : Circle) (z : ℂ) :
    pre p neg (a*z) = a*pre p neg z := by
  have hh : (a : ℂ)*star (a : ℂ) = 1 := by
    change (a : ℂ)*(starRingEnd ℂ) (a : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero a)]
  have he : ((a : ℂ)*z)*star ((a : ℂ)*z) = z*star z := by
    rw [star_mul]
    calc
      _ = ((a : ℂ)*star (a : ℂ))*(z*star z) := by ring
      _ = _ := by rw [hh,one_mul]
  cases neg <;> simp only [pre, Bool.false_eq_true, ↓reduceIte, he] <;> ring

theorem Row.kernel_charge (r : Row) (a : Circle) (z : ℂ) :
    r.kernel (a*z) = a*r.kernel z := by
  cases r with
  | helper cs =>
    unfold Row.kernel
    refine gaussianRoundingKernel_charge
      (A := fun x => ∑ j : Fin cs.size, (cs[j.val] : ℂ)*grade j.val x)
      (B := id) (F := fun p => Cell.unitPhase p.1)
      (Cell.unitPhase_measurable.comp measurable_fst) ?_ ?_ (fun _ _ => rfl) a z
    · intro b x _ hx _
      simpa only [Cell.unitPhase, ite_eq_right (mul_ne_zero (Circle.coe_ne_zero b) hx),
        ite_eq_right hx] using phase_charge b x
    · intro b x
      simp only [grade_charge, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  | cell p q negP negQ shifts =>
    unfold Row.kernel
    exact gaussianRoundingKernel_charge (A := pre p negP) (B := pre q negQ) (Cell.rule_measurable shifts)
      (fun b _ _ _ hw => Cell.rule_charge (a := b) _ hw)
      (pre_charge p negP) (pre_charge q negQ) a z

/-- The physical six-row mixture has charge one, including at the origin. -/
theorem sixRowKernel_charge (a : Circle) (z : ℂ) :
    sixRowKernel (a*z) = a*sixRowKernel z := by
  simp only [sixRowKernel, Row.kernel_charge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The remaining coefficient certificate for the specified six-row rounding rule. -/
theorem sixRow_comparison_of_coefficients {lead tail : ℝ} {c : ℕ → ℂ}
    (hmass : HasSum (fun k => ‖c k‖) tail)
    (hpay : 1 ≤ (candidate : ℝ)*(lead-tail))
    (hseries : ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun k => c k * grade (k+1) z) (sixRowKernel z - (lead : ℂ)*z)) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      (candidate : ℝ) < haagerupGamma⁻¹ :=
  comparison_of_kernel sixRowKernel_valid hmass hpay hseries

/-- A real-axis coefficient calculation suffices for the actual six-row witness. -/
theorem sixRow_comparison_of_radial {lead tail : ℝ} {c : ℕ → ℂ}
    (hmass : HasSum (fun k => ‖c k‖) tail)
    (hpay : 1 ≤ (candidate : ℝ)*(lead-tail))
    (hseries : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      HasSum (fun k => c k*(r : ℂ)^(2*k+3)) (sixRowKernel r-(lead : ℂ)*r)) :
    IsGrothendieckBound (candidate : ℝ) ∧ complexGrothendieckConstant ≤ candidate ∧
      complexGrothendieckConstant < haagerupGamma⁻¹ := by
  obtain ⟨hb, hg, hc⟩ := sixRow_comparison_of_coefficients hmass hpay
    (disk_series_of_radial sixRowKernel_charge hseries)
  exact ⟨hb, hg, hg.trans_lt hc⟩

private def signed {R : Type*} [Neg R] (b : Bool) (x : R) : R := if b then -x else x

private noncomputable def polyCov (cs : Array ℚ) (t : ℂ) : ℂ :=
  ∑ j : Fin cs.size, (cs[j.val] : ℂ)*t^(2*j.val+1)

private noncomputable def cellCov (p : ℚ) (b : Bool) (t : ℂ) : ℂ :=
  signed b (t*(1-(p : ℂ)-(p : ℂ)*t^2))

private theorem polyCov_lt {cs : Array ℚ} (hcs : (Row.helper cs).Valid) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖polyCov cs z‖ < 1 := by
  have hh : ∑ j : Fin cs.size, |(cs[j.val] : ℝ)| ≤ 1 := by exact_mod_cast hcs
  apply lt_of_le_of_lt _ hz
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j : Fin cs.size, |(cs[j.val] : ℝ)| * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow, pow_succ]
      have hp : ‖z‖^(2*j.val) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    _ ≤ ‖z‖ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hh

private theorem cellCov_lt {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖cellCov p b z‖ < 1 := by
  have hp₀ : 0 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₁ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
  have hu : ‖1-(p : ℂ)-(p : ℂ)*z^2‖ ≤ 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp₀, Real.norm_of_nonneg (sub_nonneg.mpr hp₁)]
    linarith [mul_le_of_le_one_right hp₀ (show ‖z‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg z) hz.le)]
  have he := (mul_le_of_le_one_right (norm_nonneg z) hu).trans_lt hz
  cases b <;> simpa [cellCov, signed, norm_mul] using he

/-- On the real axis each input covariance is an ordinary odd polynomial. -/
noncomputable def Row.continuation : Row → ℂ → ℂ
  | .helper cs => fun t => densityKernel (fun p => Cell.unitPhase p.1) (polyCov cs t) t
  | .cell p q a b shifts => fun t => densityKernel (Cell.rule shifts) (cellCov p a t) (cellCov q b t)

theorem Row.continuation_analytic (r : Row) (hr : r.Valid) :
    AnalyticOnNhd ℂ r.continuation (Metric.ball 0 1) := by
  cases r with
  | helper cs =>
    apply (densityKernel_analytic (Cell.unitPhase_measurable.comp measurable_fst)
      (fun p => (Cell.unitPhase_norm p.1).le) (X := polyCov cs) (Y := id)
      (by unfold polyCov; fun_prop) differentiable_id).mono
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (polyCov_lt hr hz),(Complex.abs_re_le_norm _).trans_lt hz⟩
  | cell p q a b shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    have dd (t : ℚ) (s : Bool) : Differentiable ℂ (cellCov t s) := by
      cases s <;> unfold cellCov signed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    apply (densityKernel_analytic (Cell.rule_measurable shifts) (fun w => (Cell.rule_norm _ w).le)
      (dd p a) (dd q b)).mono
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (cellCov_lt hp hp' a hz),
      (Complex.abs_re_le_norm _).trans_lt (cellCov_lt hq hq' b hz)⟩

theorem Row.continuation_real (r : Row) (hr : r.Valid) (t : ℝ) (ht : |t| < 1) :
    r.kernel (t : ℂ) = r.continuation (t : ℂ) := by
  have hn : ‖(t : ℂ)‖ < 1 := by simpa using ht
  cases r with
  | helper cs =>
    let v := ∑ j : Fin cs.size, (cs[j.val] : ℝ)*t^(2*j.val+1)
    have hv : polyCov cs (t : ℂ) = (v : ℂ) := by simp [v, polyCov]
    have hg (j : ℕ) : grade j (t : ℂ) = (t : ℂ)^(2*j+1) := by
      change (t : ℂ)*((t : ℂ)*(starRingEnd ℂ) (t : ℂ))^j = _
      rw [Complex.conj_ofReal, ← sq, ← pow_mul, pow_succ, mul_comm]
    simp only [Row.continuation, Row.kernel]
    rw [hv]
    apply gaussianRoundingKernel_eq_density (Cell.unitPhase_measurable.comp measurable_fst)
    · simpa only [hv, Complex.norm_real, Real.norm_eq_abs] using polyCov_lt hr hn
    · exact ht
    · simpa only [polyCov,hg] using hv
    · rfl
  | cell p q a b shifts =>
    obtain ⟨hp,hp',hq,hq'⟩ := hr
    let val (j : ℚ) (s : Bool) := signed s (t*(1-(j : ℝ)-(j : ℝ)*t^2))
    have ev (j : ℚ) (s : Bool) : cellCov j s (t : ℂ) = (val j s : ℂ) := by
      cases s <;> simp [val,cellCov,signed]
    have ep (j : ℚ) (s : Bool) : pre j s (t : ℂ) = (val j s : ℂ) := by
      cases s <;> simp [val,pre,signed,pow_two]
    simp only [Row.continuation, Row.kernel]
    rw [ev,ev]
    apply gaussianRoundingKernel_eq_density (Cell.rule_measurable shifts)
    · simpa only [ev, Complex.norm_real,Real.norm_eq_abs] using cellCov_lt hp hp' a hn
    · simpa only [ev, Complex.norm_real,Real.norm_eq_abs] using cellCov_lt hq hq' b hn
    · exact ep p a
    · exact ep q b

noncomputable def sixRowContinuation (z : ℂ) : ℂ :=
  ∑ j, (weight j : ℂ) * (rows j).continuation z

theorem sixRowContinuation_analytic : AnalyticOnNhd ℂ sixRowContinuation (Metric.ball 0 1) := by
  have h := Finset.analyticOnNhd_sum (f := fun j z => (weight j : ℂ)*(rows j).continuation z) Finset.univ
    (fun j _ => analyticOnNhd_const.mul ((rows j).continuation_analytic (budget j)))
  have he : sixRowContinuation = ∑ j, fun z => (weight j : ℂ)*(rows j).continuation z := by
    funext z
    simp only [sixRowContinuation, Finset.sum_apply]
  rw [he]
  exact h

theorem sixRowContinuation_real (t : ℝ) (ht : |t| < 1) :
    sixRowKernel (t : ℂ) = sixRowContinuation (t : ℂ) := by
  unfold sixRowKernel sixRowContinuation
  exact Finset.sum_congr rfl fun j _ => congrArg ((weight j : ℂ)*·) ((rows j).continuation_real (budget j) t ht)

end Witness
end Grothendieck
