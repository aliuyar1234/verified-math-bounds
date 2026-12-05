import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.Terminals.Case40
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45
private def k93 : Key := .left k46
private def k94 : Key := .right k46
private def k95 : Key := .left k47
private def k96 : Key := .right k47
private def k97 : Key := .left k48
private def k98 : Key := .right k48

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 47930 56548 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row19 : Row := ⟨[(k0, 253924000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 238245656⟩
private def row20 : Row := ⟨[(k0, 286922000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 250949886⟩
private def row128 : Row := ⟨[(k51, 1038787878), (k5, -1000000000)], 52727275⟩
private def row176 : Row := ⟨[(k53, 1072874493), (k4, -1000000000)], 56680164⟩
private def row222 : Row := ⟨[(k55, 1122241086), (k2, -1000000000)], 31833619⟩
private def row224 : Row := ⟨[(k55, 1122241086), (k3, -1000000000)], 53056030⟩
private def row274 : Row := ⟨[(k57, 1177777777), (k3, -1000000000)], 64814817⟩
private def row276 : Row := ⟨[(k57, 1177777777), (k4, -1000000000)], 90740743⟩
private def row317 : Row := ⟨[(k58, 1892857142), (k24, -1000000000)], 33482145⟩
private def row320 : Row := ⟨[(k59, 1261420171), (k1, -1000000000)], 16018395⟩
private def row322 : Row := ⟨[(k59, 1261420171), (k2, -1000000000)], 48055181⟩
private def row367 : Row := ⟨[(k60, 1640588235), (k24, -1000000000)], 27095591⟩
private def row472 : Row := ⟨[(k65, 1420168067), (k2, -1000000000)], 63025213⟩
private def row515 : Row := ⟨[(k66, 1408333333), (k23, -1000000000)], 61979169⟩
private def row870 : Row := ⟨[(k81, 1420168067), (k25, -1000000000)], 21008406⟩
private def row917 : Row := ⟨[(k82, 1408333333), (k48, -1000000000)], 20659725⟩
private def row970 : Row := ⟨[(k85, 1640588235), (k25, -1000000000)], 27095591⟩
private def row972 : Row := ⟨[(k85, 1640588235), (k26, -1000000000)], 81286767⟩
private def row1015 : Row := ⟨[(k86, 1261420171), (k47, -1000000000)], 48055181⟩
private def row1017 : Row := ⟨[(k86, 1261420171), (k48, -1000000000)], 16018395⟩
private def row1020 : Row := ⟨[(k87, 1892857142), (k25, -1000000000)], 33482145⟩
private def row1063 : Row := ⟨[(k88, 1177777777), (k46, -1000000000)], 64814817⟩
private def row1111 : Row := ⟨[(k90, 1122241086), (k45, -1000000000)], 74278441⟩
private def row1115 : Row := ⟨[(k90, 1122241086), (k47, -1000000000)], 31833619⟩
private def row1159 : Row := ⟨[(k92, 1072874493), (k44, -1000000000)], 72874496⟩
private def row1161 : Row := ⟨[(k92, 1072874493), (k45, -1000000000)], 56680164⟩
private def row1293 : Row := ⟨[(k65, 1420168067), (k67, -1520833334)], 4⟩
private def row1351 : Row := ⟨[(k58, 1153854166), (k54, 983234126), (k56, -2127921627)], 6⟩
private def row1393 : Row := ⟨[(k85, 584361904), (k89, 675442016), (k87, -1254481793)], 6⟩
private def row1477 : Row := ⟨[(k52, 3693965517), (k86, 1261420171), (k0, -1000000000)], 4⟩
private def row1525 : Row := ⟨[(k56, 2203333333), (k86, 1261420171), (k0, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k60, 1640588235), (k86, 1261420171), (k0, -1000000000)], 4⟩
private def row1650 : Row := ⟨[(k65, 1420168067), (k91, 2760416666), (k0, -1000000000)], 4⟩
private def row1668 : Row := ⟨[(k67, 1520833333), (k85, 1640588235), (k0, -1000000000)], 4⟩
private def row1731 : Row := ⟨[(k97, -1000000000), (k98, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1733 : Row := ⟨[(k97, -1000000000), (k98, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1735 : Row := ⟨[(k97, -1000000000), (k98, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1737 : Row := ⟨[(k97, -1000000000), (k98, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1739 : Row := ⟨[(k97, -1000000000), (k98, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1741 : Row := ⟨[(k97, -1000000000), (k98, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1743 : Row := ⟨[(k97, -1000000000), (k98, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1760 : Row := ⟨[(k97, 1000000000), (k98, 687500000), (k17, -1000000000)], 0⟩
private def row1762 : Row := ⟨[(k97, 1000000000), (k98, 729166666), (k18, -1000000000)], 2⟩
private def row1764 : Row := ⟨[(k97, 1000000000), (k98, 770833333), (k19, -1000000000)], 2⟩
private def row1766 : Row := ⟨[(k97, 1000000000), (k98, 812500000), (k20, -1000000000)], 0⟩
private def row1768 : Row := ⟨[(k97, 1000000000), (k98, 854166666), (k21, -1000000000)], 2⟩
private def row1770 : Row := ⟨[(k97, 1000000000), (k98, 895833333), (k22, -1000000000)], 2⟩
private def row1772 : Row := ⟨[(k97, 1000000000), (k98, 937500000), (k23, -1000000000)], 0⟩
private def row1860 : Row := ⟨[(k0, -45783097), (k51, -1036051133), (k37, -1000000000), (k52, -9731965)], -148894700⟩
private def row1861 : Row := ⟨[(k0, -507971642), (k51, -855228633), (k38, -1000000000), (k52, -652743010)], -321170939⟩
private def row1884 : Row := ⟨[(k0, -188629620), (k53, -999281832), (k37, -1000000000), (k54, -189347788)], -244270130⟩
private def row1907 : Row := ⟨[(k0, -160702316), (k55, -1082315936), (k36, -1000000000), (k56, -78386380)], -258025617⟩
private def row1930 : Row := ⟨[(k0, -187917623), (k57, -1161076858), (k35, -1000000000), (k58, -26840765)], -275826261⟩
private def row1934 : Row := ⟨[(k0, -863538059), (k57, -48290257), (k39, -1000000000), (k58, -1815247803)], -610894371⟩
private def row1953 : Row := ⟨[(k0, -267596910), (k59, -1240871340), (k34, -1000000000), (k60, -26725571)], -306360190⟩
private def row1957 : Row := ⟨[(k0, -620526381), (k59, -66741983), (k38, -1000000000), (k60, -1553784399)], -544166613⟩
private def row2024 : Row := ⟨[(k0, -419383663), (k65, -1326039472), (k33, -1000000000), (k66, -93344191)], -354715062⟩
private def row2223 : Row := ⟨[(k0, -408951773), (k81, -74212739), (k16, -1000000000), (k82, -1334739035)], -349815174⟩
private def row2266 : Row := ⟨[(k0, -620526381), (k85, -1553784399), (k11, -1000000000), (k86, -66741983)], -544166613⟩
private def row2270 : Row := ⟨[(k0, -267596910), (k85, -26725571), (k15, -1000000000), (k86, -1240871340)], -306360190⟩
private def row2289 : Row := ⟨[(k0, -863538059), (k87, -1815247803), (k10, -1000000000), (k88, -48290257)], -610894371⟩
private def row2293 : Row := ⟨[(k0, -187917623), (k87, -26840765), (k14, -1000000000), (k88, -1161076858)], -275826261⟩
private def row2316 : Row := ⟨[(k0, -160702316), (k89, -78386380), (k13, -1000000000), (k90, -1082315936)], -258025617⟩
private def row2339 : Row := ⟨[(k0, -188629620), (k91, -189347788), (k12, -1000000000), (k92, -999281832)], -244270130⟩

def weights : Dual := [(38286518, row19), (100000000, row20), (5761938, row128), (2709966, row176), (2659519, row222), (2897431, row224), (2864508, row274), (3051972, row276), (5265841, row317), (5761938, row320), (23533, row322), (496097, row367), (3078886, row472), (381901, row515), (301098, row870), (5460841, row917), (3024939, row970), (381901, row972), (2592957, row1015), (301098, row1017), (2435902, row1020), (5761938, row1063), (2387968, row1111), (3168981, row1115), (1992735, row1159), (3373970, row1161), (1905918, row1293), (560310, row1351), (668684, row1393), (633608, row1477), (746121, row1525), (1699157, row1573), (395234, row1650), (1905918, row1668), (5380037, row1731), (5761938, row1733), (5761938, row1735), (5761938, row1737), (5761938, row1739), (5761938, row1741), (5761938, row1743), (5761938, row1760), (5761938, row1762), (5761938, row1764), (5761938, row1766), (5761938, row1768), (5761938, row1770), (5380037, row1772), (2852395, row1860), (3543151, row1861), (2909543, row1884), (5761938, row1907), (5761938, row1930), (5761938, row1934), (5761938, row1953), (2218787, row1957), (5761938, row2024), (5761938, row2223), (5761938, row2266), (5761938, row2270), (1992735, row2289), (5761938, row2293), (5761938, row2316), (5761938, row2339)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -111799881523868439640 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case40

namespace AmbidextrousSofa.Terminals.Case41
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45
private def k93 : Key := .left k46
private def k94 : Key := .right k46
private def k95 : Key := .left k47
private def k96 : Key := .right k47
private def k97 : Key := .left k48
private def k98 : Key := .right k48

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 47930 56548 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-28122) (-10025) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row20 : Row := ⟨[(k0, 286922000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 250949886⟩
private def row124 : Row := ⟨[(k51, 1038787878), (k3, -1000000000)], 29292932⟩
private def row172 : Row := ⟨[(k53, 1072874493), (k2, -1000000000)], 24291500⟩
private def row174 : Row := ⟨[(k53, 1072874493), (k3, -1000000000)], 40485832⟩
private def row176 : Row := ⟨[(k53, 1072874493), (k4, -1000000000)], 56680164⟩
private def row226 : Row := ⟨[(k55, 1122241086), (k4, -1000000000)], 74278441⟩
private def row367 : Row := ⟨[(k60, 1640588235), (k24, -1000000000)], 27095591⟩
private def row374 : Row := ⟨[(k61, 1327272727), (k3, -1000000000)], 90909093⟩
private def row417 : Row := ⟨[(k62, 1520833333), (k24, -1000000000)], 23871530⟩
private def row470 : Row := ⟨[(k65, 1420168067), (k1, -1000000000)], 21008406⟩
private def row472 : Row := ⟨[(k65, 1420168067), (k2, -1000000000)], 63025213⟩
private def row515 : Row := ⟨[(k66, 1408333333), (k23, -1000000000)], 61979169⟩
private def row517 : Row := ⟨[(k66, 1408333333), (k24, -1000000000)], 20659725⟩
private def row570 : Row := ⟨[(k69, 1640588235), (k1, -1000000000)], 27095591⟩
private def row615 : Row := ⟨[(k70, 1261420171), (k23, -1000000000)], 48055181⟩
private def row674 : Row := ⟨[(k73, 1177777777), (k27, -1000000000)], 64814817⟩
private def row720 : Row := ⟨[(k75, 1261420171), (k25, -1000000000)], 16018395⟩
private def row815 : Row := ⟨[(k78, 1520833333), (k47, -1000000000)], 71614586⟩
private def row822 : Row := ⟨[(k79, 1408333333), (k26, -1000000000)], 61979169⟩
private def row867 : Row := ⟨[(k80, 1420168067), (k48, -1000000000)], 21008406⟩
private def row870 : Row := ⟨[(k81, 1420168067), (k25, -1000000000)], 21008406⟩
private def row872 : Row := ⟨[(k81, 1420168067), (k26, -1000000000)], 63025213⟩
private def row917 : Row := ⟨[(k82, 1408333333), (k48, -1000000000)], 20659725⟩
private def row1063 : Row := ⟨[(k88, 1177777777), (k46, -1000000000)], 64814817⟩
private def row1163 : Row := ⟨[(k92, 1072874493), (k46, -1000000000)], 40485832⟩
private def row1165 : Row := ⟨[(k92, 1072874493), (k47, -1000000000)], 24291500⟩
private def row1215 : Row := ⟨[(k94, 1038787878), (k47, -1000000000)], 17575760⟩
private def row1227 : Row := ⟨[(k57, 1892857142), (k55, -2203333334)], 4⟩
private def row1279 : Row := ⟨[(k58, 1177777777), (k60, -1261420172)], 4⟩
private def row1332 : Row := ⟨[(k91, 2760416666), (k93, -3693965518)], 4⟩
private def row1380 : Row := ⟨[(k80, 219777970), (k76, 225465995), (k78, -444364496)], 6⟩
private def row1407 : Row := ⟨[(k52, 3693965517), (k76, 1640588235), (k0, -1000000000)], 4⟩
private def row1427 : Row := ⟨[(k54, 2760416666), (k74, 1892857142), (k0, -1000000000)], 4⟩
private def row1515 : Row := ⟨[(k62, 1520833333), (k74, 1892857142), (k0, -1000000000)], 4⟩
private def row1572 : Row := ⟨[(k65, 1420168067), (k87, 1892857142), (k0, -1000000000)], 4⟩
private def row1651 : Row := ⟨[(k95, -1000000000), (k96, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1653 : Row := ⟨[(k95, -1000000000), (k96, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1655 : Row := ⟨[(k95, -1000000000), (k96, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1657 : Row := ⟨[(k95, -1000000000), (k96, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1659 : Row := ⟨[(k95, -1000000000), (k96, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1661 : Row := ⟨[(k95, -1000000000), (k96, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1663 : Row := ⟨[(k95, -1000000000), (k96, -354166667), (k0, -148809524), (k33, -1000000000)], 4⟩
private def row1678 : Row := ⟨[(k95, 1000000000), (k96, 687500000), (k17, -1000000000)], 0⟩
private def row1680 : Row := ⟨[(k95, 1000000000), (k96, 729166666), (k18, -1000000000)], 2⟩
private def row1682 : Row := ⟨[(k95, 1000000000), (k96, 770833333), (k19, -1000000000)], 2⟩
private def row1684 : Row := ⟨[(k95, 1000000000), (k96, 812500000), (k20, -1000000000)], 0⟩
private def row1686 : Row := ⟨[(k95, 1000000000), (k96, 854166666), (k21, -1000000000)], 2⟩
private def row1688 : Row := ⟨[(k95, 1000000000), (k96, 895833333), (k22, -1000000000)], 2⟩
private def row1702 : Row := ⟨[(k97, 1000000000), (k98, 187500000), (k5, -1000000000)], 0⟩
private def row1704 : Row := ⟨[(k97, 1000000000), (k98, 229166666), (k6, -1000000000)], 2⟩
private def row1706 : Row := ⟨[(k97, 1000000000), (k98, 270833333), (k7, -1000000000)], 2⟩
private def row1708 : Row := ⟨[(k97, 1000000000), (k98, 312500000), (k8, -1000000000)], 0⟩
private def row1710 : Row := ⟨[(k97, 1000000000), (k98, 354166666), (k9, -1000000000)], 2⟩
private def row1712 : Row := ⟨[(k97, 1000000000), (k98, 395833333), (k10, -1000000000)], 2⟩
private def row1725 : Row := ⟨[(k97, -1000000000), (k98, -645833334), (k0, -38787879), (k40, -1000000000)], 4⟩
private def row1729 : Row := ⟨[(k97, -1000000000), (k98, -729166667), (k0, -38787879), (k42, -1000000000)], 4⟩
private def row1731 : Row := ⟨[(k97, -1000000000), (k98, -770833334), (k0, -38787879), (k43, -1000000000)], 4⟩
private def row1733 : Row := ⟨[(k97, -1000000000), (k98, -812500000), (k0, -38787879), (k44, -1000000000)], 2⟩
private def row1735 : Row := ⟨[(k97, -1000000000), (k98, -854166667), (k0, -38787879), (k45, -1000000000)], 4⟩
private def row1739 : Row := ⟨[(k97, -1000000000), (k98, -937500000), (k0, -38787879), (k47, -1000000000)], 2⟩
private def row1786 : Row := ⟨[(k0, 691948658), (k93, 962660443), (k94, -270711786)], 338375136⟩
private def row1826 : Row := ⟨[(k0, -614652461), (k51, -813491787), (k39, -1000000000), (k52, -801160674)], -389621878⟩
private def row1849 : Row := ⟨[(k0, -116660237), (k53, -1045037201), (k38, -1000000000), (k54, -71623036)], -236098595⟩
private def row1850 : Row := ⟨[(k0, -868470070), (k53, -567065387), (k39, -1000000000), (k54, -1301404683)], -552344172⟩
private def row1851 : Row := ⟨[(k0, -1683466903), (k53, -48921705), (k40, -1000000000), (k54, -2634545199)], -871029893⟩
private def row1896 : Row := ⟨[(k0, -318571126), (k57, -945882853), (k37, -1000000000), (k58, -372688274)], -385542515⟩
private def row1944 : Row := ⟨[(k0, -517000112), (k61, -26284948), (k37, -1000000000), (k62, -1490715165)], -543834839⟩
private def row1989 : Row := ⟨[(k0, -419869189), (k65, -1384302632), (k34, -1000000000), (k66, -35566558)], -400013081⟩
private def row1990 : Row := ⟨[(k0, -414886739), (k65, -786408575), (k35, -1000000000), (k66, -628478164)], -456256874⟩
private def row1991 : Row := ⟨[(k0, -409137990), (k65, -96558711), (k36, -1000000000), (k66, -1312579279)], -504023603⟩
private def row2036 : Row := ⟨[(k0, -607253050), (k69, -1496353216), (k33, -1000000000), (k70, -110899835)], -450437378⟩
private def row2091 : Row := ⟨[(k0, -574767052), (k73, -523913092), (k16, -1000000000), (k74, -1050853960)], -448966466⟩
private def row2113 : Row := ⟨[(k0, -268471474), (k75, -1237961830), (k14, -1000000000), (k76, -30509645)], -431720891⟩
private def row2115 : Row := ⟨[(k0, -607253050), (k75, -110899835), (k16, -1000000000), (k76, -1496353216)], -450437378⟩
private def row2162 : Row := ⟨[(k0, -419869189), (k79, -35566558), (k15, -1000000000), (k80, -1384302632)], -400013081⟩
private def row2183 : Row := ⟨[(k0, -420168068), (k81, -1420168068), (k12, -1000000000)], -483193273⟩
private def row2184 : Row := ⟨[(k0, -419047305), (k81, -1285676582), (k13, -1000000000), (k82, -133370724)], -506978714⟩
private def row2255 : Row := ⟨[(k0, -318571126), (k87, -372688274), (k12, -1000000000), (k88, -945882853)], -385542515⟩
private def row2302 : Row := ⟨[(k0, -116660237), (k91, -71623036), (k11, -1000000000), (k92, -1045037201)], -236098595⟩

def weights : Dual := [(100000000, row20), (1080708, row124), (115764, row172), (3039470, row174), (2381829, row176), (1784838, row226), (442617, row367), (46488, row374), (1818819, row417), (1843857, row470), (4050902, row472), (3942769, row515), (1905231, row517), (2322809, row570), (223898, row615), (1619959, row674), (4135330, row720), (546329, row815), (105227, row822), (3772079, row867), (31336, row870), (4061440, row872), (394588, row917), (3088729, row1063), (1077938, row1163), (2980619, row1165), (108110, row1215), (909085, row1227), (575662, row1279), (108110, row1332), (1869805, row1380), (299302, row1407), (1539635, row1427), (482140, row1515), (757240, row1572), (2546707, row1651), (4166667, row1653), (4166667, row1655), (4166667, row1657), (4166667, row1659), (4166667, row1661), (1619959, row1663), (4166667, row1678), (4166667, row1680), (4166667, row1682), (4166667, row1684), (4166667, row1686), (4166667, row1688), (4166667, row1702), (4166667, row1704), (4166667, row1706), (4166667, row1708), (4166667, row1710), (408235, row1712), (4043292, row1725), (4166667, row1729), (4166667, row1731), (4166667, row1733), (4166667, row1735), (531609, row1739), (414846, row1786), (1380010, row1826), (4166667, row1849), (2786657, row1850), (123375, row1851), (1819220, row1896), (2347447, row1944), (4166667, row1989), (4166667, row1990), (4166667, row1991), (2546707, row2036), (3641734, row2091), (4166667, row2113), (524933, row2115), (4166667, row2162), (320698, row2183), (4166667, row2184), (3845969, row2255), (4166667, row2302)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -262970946146784066920 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case41

namespace AmbidextrousSofa.Terminals.Case42
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45
private def k93 : Key := .left k46
private def k94 : Key := .right k46
private def k95 : Key := .left k47
private def k96 : Key := .right k47

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-38867) (-28121) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero))))))

private def row14 : Row := ⟨[(k0, 88934000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 179674206⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1579 : Row := ⟨[(k93, -1000000000), (k94, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1581 : Row := ⟨[(k93, -1000000000), (k94, -354166667), (k0, -148809524), (k33, -1000000000)], 4⟩
private def row1583 : Row := ⟨[(k93, -1000000000), (k94, -395833334), (k0, -148809524), (k34, -1000000000)], 4⟩
private def row1585 : Row := ⟨[(k93, -1000000000), (k94, -437500000), (k0, -148809524), (k35, -1000000000)], 2⟩
private def row1590 : Row := ⟨[(k93, 1000000000), (k94, 562500000), (k14, -1000000000)], 0⟩
private def row1592 : Row := ⟨[(k93, 1000000000), (k94, 604166666), (k15, -1000000000)], 2⟩
private def row1594 : Row := ⟨[(k93, 1000000000), (k94, 645833333), (k16, -1000000000)], 2⟩
private def row1596 : Row := ⟨[(k93, 1000000000), (k94, 687500000), (k17, -1000000000)], 0⟩
private def row1598 : Row := ⟨[(k93, 1000000000), (k94, 729166666), (k18, -1000000000)], 2⟩
private def row1600 : Row := ⟨[(k93, 1000000000), (k94, 770833333), (k19, -1000000000)], 2⟩
private def row1602 : Row := ⟨[(k93, 1000000000), (k94, 812500000), (k20, -1000000000)], 0⟩
private def row1604 : Row := ⟨[(k93, 1000000000), (k94, 854166666), (k21, -1000000000)], 2⟩
private def row1606 : Row := ⟨[(k93, 1000000000), (k94, 895833333), (k22, -1000000000)], 2⟩
private def row1608 : Row := ⟨[(k93, 1000000000), (k94, 937500000), (k23, -1000000000)], 0⟩
private def row1610 : Row := ⟨[(k93, 1000000000), (k94, 979166666), (k24, -1000000000)], 2⟩
private def row1612 : Row := ⟨[(k95, 1000000000), (k96, 20833333), (k1, -1000000000)], 2⟩
private def row1614 : Row := ⟨[(k95, 1000000000), (k96, 62500000), (k2, -1000000000)], 0⟩
private def row1616 : Row := ⟨[(k95, 1000000000), (k96, 104166666), (k3, -1000000000)], 2⟩
private def row1618 : Row := ⟨[(k95, 1000000000), (k96, 145833333), (k4, -1000000000)], 2⟩
private def row1620 : Row := ⟨[(k95, 1000000000), (k96, 187500000), (k5, -1000000000)], 0⟩
private def row1622 : Row := ⟨[(k95, 1000000000), (k96, 229166666), (k6, -1000000000)], 2⟩
private def row1624 : Row := ⟨[(k95, 1000000000), (k96, 270833333), (k7, -1000000000)], 2⟩
private def row1626 : Row := ⟨[(k95, 1000000000), (k96, 312500000), (k8, -1000000000)], 0⟩
private def row1628 : Row := ⟨[(k95, 1000000000), (k96, 354166666), (k9, -1000000000)], 2⟩
private def row1630 : Row := ⟨[(k95, 1000000000), (k96, 395833333), (k10, -1000000000)], 2⟩
private def row1632 : Row := ⟨[(k95, 1000000000), (k96, 437500000), (k11, -1000000000)], 0⟩
private def row1639 : Row := ⟨[(k95, -1000000000), (k96, -562500000), (k0, -72874494), (k38, -1000000000)], 2⟩
private def row1641 : Row := ⟨[(k95, -1000000000), (k96, -604166667), (k0, -72874494), (k39, -1000000000)], 4⟩
private def row1643 : Row := ⟨[(k95, -1000000000), (k96, -645833334), (k0, -72874494), (k40, -1000000000)], 4⟩
private def row1645 : Row := ⟨[(k95, -1000000000), (k96, -687500000), (k0, -72874494), (k41, -1000000000)], 2⟩
private def row1647 : Row := ⟨[(k95, -1000000000), (k96, -729166667), (k0, -72874494), (k42, -1000000000)], 4⟩
private def row1649 : Row := ⟨[(k95, -1000000000), (k96, -770833334), (k0, -72874494), (k43, -1000000000)], 4⟩
private def row1651 : Row := ⟨[(k95, -1000000000), (k96, -812500000), (k0, -72874494), (k44, -1000000000)], 2⟩
private def row1653 : Row := ⟨[(k95, -1000000000), (k96, -854166667), (k0, -72874494), (k45, -1000000000)], 4⟩
private def row1655 : Row := ⟨[(k95, -1000000000), (k96, -895833334), (k0, -72874494), (k46, -1000000000)], 4⟩
private def row1657 : Row := ⟨[(k95, -1000000000), (k96, -937500000), (k0, -72874494), (k47, -1000000000)], 2⟩
private def row1659 : Row := ⟨[(k95, -1000000000), (k96, -979166667), (k0, -72874494), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row14), (23762240, row16), (5156760, row1565), (5156760, row1567), (5156760, row1569), (5156760, row1571), (5156760, row1573), (5156760, row1575), (5156760, row1577), (5156760, row1579), (5156760, row1581), (5156760, row1583), (5156760, row1585), (5156760, row1590), (5156760, row1592), (5156760, row1594), (5156760, row1596), (5156760, row1598), (5156760, row1600), (5156760, row1602), (5156760, row1604), (5156760, row1606), (5156760, row1608), (5156760, row1610), (5156760, row1612), (5156760, row1614), (5156760, row1616), (5156760, row1618), (5156760, row1620), (5156760, row1622), (5156760, row1624), (5156760, row1626), (5156760, row1628), (5156760, row1630), (5156760, row1632), (5156760, row1639), (5156760, row1641), (5156760, row1643), (5156760, row1645), (5156760, row1647), (5156760, row1649), (5156760, row1651), (5156760, row1653), (5156760, row1655), (5156760, row1657), (5156760, row1659)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -59712089001429883200 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case42

namespace AmbidextrousSofa.Terminals.Case43
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45
private def k93 : Key := .left k46
private def k94 : Key := .right k46

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-47931) (-38866) .zero .zero) .zero))))))

private def row11 : Row := ⟨[(k0, -10060000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 148491096⟩
private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -354166667), (k0, -148809524), (k33, -1000000000)], 4⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -395833334), (k0, -148809524), (k34, -1000000000)], 4⟩
private def row1506 : Row := ⟨[(k91, 1000000000), (k92, 520833333), (k13, -1000000000)], 2⟩
private def row1509 : Row := ⟨[(k91, -1000000000), (k92, -562500000), (k0, -148809524), (k38, -1000000000)], 2⟩
private def row1510 : Row := ⟨[(k91, 1000000000), (k92, 604166666), (k15, -1000000000)], 2⟩
private def row1512 : Row := ⟨[(k91, 1000000000), (k92, 645833333), (k16, -1000000000)], 2⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 687500000), (k17, -1000000000)], 0⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1522 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1526 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1528 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k93, 1000000000), (k94, 20833333), (k1, -1000000000)], 2⟩
private def row1532 : Row := ⟨[(k93, 1000000000), (k94, 62500000), (k2, -1000000000)], 0⟩
private def row1534 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1536 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1538 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1540 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1542 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1544 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1546 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1548 : Row := ⟨[(k93, 1000000000), (k94, 395833333), (k10, -1000000000)], 2⟩
private def row1559 : Row := ⟨[(k93, -1000000000), (k94, -604166667), (k0, -108932462), (k39, -1000000000)], 4⟩
private def row1561 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -108932462), (k40, -1000000000)], 4⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -108932462), (k41, -1000000000)], 2⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -108932462), (k42, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -108932462), (k43, -1000000000)], 4⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -108932462), (k44, -1000000000)], 2⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -108932462), (k45, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -108932462), (k46, -1000000000)], 4⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -937500000), (k0, -108932462), (k47, -1000000000)], 2⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -979166667), (k0, -108932462), (k48, -1000000000)], 4⟩

def weights : Dual := [(6743968, row11), (100000000, row15), (4447665, row1483), (4447665, row1485), (4447665, row1487), (4447665, row1489), (4447665, row1491), (4447665, row1493), (4447665, row1495), (4447665, row1497), (4447665, row1499), (4447665, row1501), (4447665, row1506), (4447665, row1509), (4447665, row1510), (4447665, row1512), (4447665, row1514), (4447665, row1516), (4447665, row1518), (4447665, row1520), (4447665, row1522), (4447665, row1524), (4447665, row1526), (4447665, row1528), (4447665, row1530), (4447665, row1532), (4447665, row1534), (4447665, row1536), (4447665, row1538), (4447665, row1540), (4447665, row1542), (4447665, row1544), (4447665, row1546), (4447665, row1548), (4447665, row1559), (4447665, row1561), (4447665, row1563), (4447665, row1565), (4447665, row1567), (4447665, row1569), (4447665, row1571), (4447665, row1573), (4447665, row1575), (4447665, row1577)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -235587596951405846150 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case43

namespace AmbidextrousSofa.Terminals.Case44
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-56548) (-47930) .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1401 : Row := ⟨[(k89, -1000000000), (k90, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1403 : Row := ⟨[(k89, -1000000000), (k90, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1405 : Row := ⟨[(k89, -1000000000), (k90, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1415 : Row := ⟨[(k89, -1000000000), (k90, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1417 : Row := ⟨[(k89, -1000000000), (k90, -354166667), (k0, -148809524), (k33, -1000000000)], 4⟩
private def row1419 : Row := ⟨[(k89, -1000000000), (k90, -395833334), (k0, -148809524), (k34, -1000000000)], 4⟩
private def row1426 : Row := ⟨[(k89, 1000000000), (k90, 562500000), (k14, -1000000000)], 0⟩
private def row1428 : Row := ⟨[(k89, 1000000000), (k90, 604166666), (k15, -1000000000)], 2⟩
private def row1430 : Row := ⟨[(k89, 1000000000), (k90, 645833333), (k16, -1000000000)], 2⟩
private def row1432 : Row := ⟨[(k89, 1000000000), (k90, 687500000), (k17, -1000000000)], 0⟩
private def row1434 : Row := ⟨[(k89, 1000000000), (k90, 729166666), (k18, -1000000000)], 2⟩
private def row1436 : Row := ⟨[(k89, 1000000000), (k90, 770833333), (k19, -1000000000)], 2⟩
private def row1438 : Row := ⟨[(k89, 1000000000), (k90, 812500000), (k20, -1000000000)], 0⟩
private def row1440 : Row := ⟨[(k89, 1000000000), (k90, 854166666), (k21, -1000000000)], 2⟩
private def row1442 : Row := ⟨[(k89, 1000000000), (k90, 895833333), (k22, -1000000000)], 2⟩
private def row1444 : Row := ⟨[(k89, 1000000000), (k90, 937500000), (k23, -1000000000)], 0⟩
private def row1446 : Row := ⟨[(k89, 1000000000), (k90, 979166666), (k24, -1000000000)], 2⟩
private def row1448 : Row := ⟨[(k91, 1000000000), (k92, 20833333), (k1, -1000000000)], 2⟩
private def row1450 : Row := ⟨[(k91, 1000000000), (k92, 62500000), (k2, -1000000000)], 0⟩
private def row1452 : Row := ⟨[(k91, 1000000000), (k92, 104166666), (k3, -1000000000)], 2⟩
private def row1454 : Row := ⟨[(k91, 1000000000), (k92, 145833333), (k4, -1000000000)], 2⟩
private def row1456 : Row := ⟨[(k91, 1000000000), (k92, 187500000), (k5, -1000000000)], 0⟩
private def row1458 : Row := ⟨[(k91, 1000000000), (k92, 229166666), (k6, -1000000000)], 2⟩
private def row1460 : Row := ⟨[(k91, 1000000000), (k92, 270833333), (k7, -1000000000)], 2⟩
private def row1462 : Row := ⟨[(k91, 1000000000), (k92, 312500000), (k8, -1000000000)], 0⟩
private def row1464 : Row := ⟨[(k91, 1000000000), (k92, 354166666), (k9, -1000000000)], 2⟩
private def row1477 : Row := ⟨[(k91, -1000000000), (k92, -604166667), (k0, -148809524), (k39, -1000000000)], 4⟩
private def row1479 : Row := ⟨[(k91, -1000000000), (k92, -645833334), (k0, -148809524), (k40, -1000000000)], 4⟩
private def row1481 : Row := ⟨[(k91, -1000000000), (k92, -687500000), (k0, -148809524), (k41, -1000000000)], 2⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -729166667), (k0, -148809524), (k42, -1000000000)], 4⟩
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -770833334), (k0, -148809524), (k43, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -812500000), (k0, -148809524), (k44, -1000000000)], 2⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -854166667), (k0, -148809524), (k45, -1000000000)], 4⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -895833334), (k0, -148809524), (k46, -1000000000)], 4⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -937500000), (k0, -148809524), (k47, -1000000000)], 2⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -979166667), (k0, -148809524), (k48, -1000000000)], 4⟩

def weights : Dual := [(94735940, row16), (100000000, row17), (8113997, row44), (16227995, row1401), (8113997, row1403), (8113997, row1405), (8113997, row1407), (8113997, row1409), (8113997, row1411), (8113997, row1413), (8113997, row1415), (8113997, row1417), (8113997, row1419), (8113997, row1426), (8113997, row1428), (8113997, row1430), (8113997, row1432), (8113997, row1434), (8113997, row1436), (8113997, row1438), (8113997, row1440), (8113997, row1442), (8113997, row1444), (8113997, row1446), (16227995, row1448), (8113997, row1450), (8113997, row1452), (8113997, row1454), (8113997, row1456), (8113997, row1458), (8113997, row1460), (8113997, row1462), (8113997, row1464), (8113997, row1477), (8113997, row1479), (8113997, row1481), (8113997, row1483), (8113997, row1485), (8113997, row1487), (8113997, row1489), (8113997, row1491), (8113997, row1493), (8113997, row1495)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -840700170851883522410 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case44

namespace AmbidextrousSofa.Terminals.Case45
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-65935) (-56547) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1319 : Row := ⟨[(k87, -1000000000), (k88, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1321 : Row := ⟨[(k87, -1000000000), (k88, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1323 : Row := ⟨[(k87, -1000000000), (k88, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1325 : Row := ⟨[(k87, -1000000000), (k88, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1335 : Row := ⟨[(k87, -1000000000), (k88, -354166667), (k0, -148809524), (k33, -1000000000)], 4⟩
private def row1337 : Row := ⟨[(k87, -1000000000), (k88, -395833334), (k0, -148809524), (k34, -1000000000)], 4⟩
private def row1339 : Row := ⟨[(k87, -1000000000), (k88, -437500000), (k0, -148809524), (k35, -1000000000)], 2⟩
private def row1340 : Row := ⟨[(k87, 1000000000), (k88, 479166666), (k12, -1000000000)], 2⟩
private def row1342 : Row := ⟨[(k87, 1000000000), (k88, 520833333), (k13, -1000000000)], 2⟩
private def row1346 : Row := ⟨[(k87, 1000000000), (k88, 604166666), (k15, -1000000000)], 2⟩
private def row1348 : Row := ⟨[(k87, 1000000000), (k88, 645833333), (k16, -1000000000)], 2⟩
private def row1350 : Row := ⟨[(k87, 1000000000), (k88, 687500000), (k17, -1000000000)], 0⟩
private def row1352 : Row := ⟨[(k87, 1000000000), (k88, 729166666), (k18, -1000000000)], 2⟩
private def row1354 : Row := ⟨[(k87, 1000000000), (k88, 770833333), (k19, -1000000000)], 2⟩
private def row1356 : Row := ⟨[(k87, 1000000000), (k88, 812500000), (k20, -1000000000)], 0⟩
private def row1358 : Row := ⟨[(k87, 1000000000), (k88, 854166666), (k21, -1000000000)], 2⟩
private def row1360 : Row := ⟨[(k87, 1000000000), (k88, 895833333), (k22, -1000000000)], 2⟩
private def row1362 : Row := ⟨[(k87, 1000000000), (k88, 937500000), (k23, -1000000000)], 0⟩
private def row1364 : Row := ⟨[(k87, 1000000000), (k88, 979166666), (k24, -1000000000)], 2⟩
private def row1366 : Row := ⟨[(k89, 1000000000), (k90, 20833333), (k1, -1000000000)], 2⟩
private def row1368 : Row := ⟨[(k89, 1000000000), (k90, 62500000), (k2, -1000000000)], 0⟩
private def row1370 : Row := ⟨[(k89, 1000000000), (k90, 104166666), (k3, -1000000000)], 2⟩
private def row1372 : Row := ⟨[(k89, 1000000000), (k90, 145833333), (k4, -1000000000)], 2⟩
private def row1374 : Row := ⟨[(k89, 1000000000), (k90, 187500000), (k5, -1000000000)], 0⟩
private def row1376 : Row := ⟨[(k89, 1000000000), (k90, 229166666), (k6, -1000000000)], 2⟩
private def row1378 : Row := ⟨[(k89, 1000000000), (k90, 270833333), (k7, -1000000000)], 2⟩
private def row1380 : Row := ⟨[(k89, 1000000000), (k90, 312500000), (k8, -1000000000)], 0⟩
private def row1393 : Row := ⟨[(k89, -1000000000), (k90, -562500000), (k0, -197802198), (k38, -1000000000)], 2⟩
private def row1395 : Row := ⟨[(k89, -1000000000), (k90, -604166667), (k0, -197802198), (k39, -1000000000)], 4⟩
private def row1397 : Row := ⟨[(k89, -1000000000), (k90, -645833334), (k0, -197802198), (k40, -1000000000)], 4⟩
private def row1399 : Row := ⟨[(k89, -1000000000), (k90, -687500000), (k0, -197802198), (k41, -1000000000)], 2⟩
private def row1405 : Row := ⟨[(k89, -1000000000), (k90, -812500000), (k0, -197802198), (k44, -1000000000)], 2⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -854166667), (k0, -197802198), (k45, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -895833334), (k0, -197802198), (k46, -1000000000)], 4⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -937500000), (k0, -197802198), (k47, -1000000000)], 2⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -979166667), (k0, -197802198), (k48, -1000000000)], 4⟩

def weights : Dual := [(86866192, row16), (100000000, row18), (7786091, row44), (15572182, row1319), (7786091, row1321), (7786091, row1323), (7786091, row1325), (7786091, row1327), (7786091, row1329), (7786091, row1331), (7786091, row1333), (7786091, row1335), (7786091, row1337), (7786091, row1339), (7786091, row1340), (7786091, row1342), (7786091, row1346), (7786091, row1348), (7786091, row1350), (7786091, row1352), (7786091, row1354), (7786091, row1356), (7786091, row1358), (7786091, row1360), (7786091, row1362), (7786091, row1364), (15572182, row1366), (7786091, row1368), (7786091, row1370), (7786091, row1372), (7786091, row1374), (7786091, row1376), (7786091, row1378), (7786091, row1380), (7786091, row1393), (7786091, row1395), (7786091, row1397), (7786091, row1399), (7786091, row1405), (7786091, row1407), (7786091, row1409), (7786091, row1411), (7786091, row1413)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -841253349696446964215 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case45

namespace AmbidextrousSofa.Terminals.Case46
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-75000) (-65934) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row11 : Row := ⟨[(k0, -10060000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 148491096⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1319 : Row := ⟨[(k87, -1000000000), (k88, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1321 : Row := ⟨[(k87, -1000000000), (k88, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1323 : Row := ⟨[(k87, -1000000000), (k88, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1325 : Row := ⟨[(k87, -1000000000), (k88, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -312500000), (k0, -148809524), (k32, -1000000000)], 2⟩
private def row1350 : Row := ⟨[(k87, 1000000000), (k88, 687500000), (k17, -1000000000)], 0⟩
private def row1352 : Row := ⟨[(k87, 1000000000), (k88, 729166666), (k18, -1000000000)], 2⟩
private def row1354 : Row := ⟨[(k87, 1000000000), (k88, 770833333), (k19, -1000000000)], 2⟩
private def row1356 : Row := ⟨[(k87, 1000000000), (k88, 812500000), (k20, -1000000000)], 0⟩
private def row1358 : Row := ⟨[(k87, 1000000000), (k88, 854166666), (k21, -1000000000)], 2⟩
private def row1360 : Row := ⟨[(k87, 1000000000), (k88, 895833333), (k22, -1000000000)], 2⟩
private def row1362 : Row := ⟨[(k87, 1000000000), (k88, 937500000), (k23, -1000000000)], 0⟩
private def row1364 : Row := ⟨[(k87, 1000000000), (k88, 979166666), (k24, -1000000000)], 2⟩
private def row1366 : Row := ⟨[(k89, 1000000000), (k90, 20833333), (k1, -1000000000)], 2⟩
private def row1368 : Row := ⟨[(k89, 1000000000), (k90, 62500000), (k2, -1000000000)], 0⟩
private def row1370 : Row := ⟨[(k89, 1000000000), (k90, 104166666), (k3, -1000000000)], 2⟩
private def row1372 : Row := ⟨[(k89, 1000000000), (k90, 145833333), (k4, -1000000000)], 2⟩
private def row1374 : Row := ⟨[(k89, 1000000000), (k90, 187500000), (k5, -1000000000)], 0⟩
private def row1376 : Row := ⟨[(k89, 1000000000), (k90, 229166666), (k6, -1000000000)], 2⟩
private def row1378 : Row := ⟨[(k89, 1000000000), (k90, 270833333), (k7, -1000000000)], 2⟩
private def row1401 : Row := ⟨[(k89, -1000000000), (k90, -729166667), (k0, -250000000), (k42, -1000000000)], 2⟩
private def row1403 : Row := ⟨[(k89, -1000000000), (k90, -770833334), (k0, -250000000), (k43, -1000000000)], 2⟩
private def row1405 : Row := ⟨[(k89, -1000000000), (k90, -812500000), (k0, -250000000), (k44, -1000000000)], 0⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -854166667), (k0, -250000000), (k45, -1000000000)], 2⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -895833334), (k0, -250000000), (k46, -1000000000)], 2⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -937500000), (k0, -250000000), (k47, -1000000000)], 0⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -979166667), (k0, -250000000), (k48, -1000000000)], 2⟩

def weights : Dual := [(24445769, row11), (100000000, row16), (5185240, row1319), (5185240, row1321), (5185240, row1323), (5185240, row1325), (5185240, row1327), (5185240, row1329), (5185240, row1331), (5185240, row1333), (5185240, row1350), (5185240, row1352), (5185240, row1354), (5185240, row1356), (5185240, row1358), (5185240, row1360), (5185240, row1362), (5185240, row1364), (5185240, row1366), (5185240, row1368), (5185240, row1370), (5185240, row1372), (5185240, row1374), (5185240, row1376), (5185240, row1378), (5185240, row1401), (5185240, row1403), (5185240, row1405), (5185240, row1407), (5185240, row1409), (5185240, row1411), (5185240, row1413)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -636532161253089915680 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case46

namespace AmbidextrousSofa.Terminals.Case47
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 47930 56548 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-76889) (-75000) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row11 : Row := ⟨[(k0, -10060000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 148491096⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1319 : Row := ⟨[(k87, -1000000000), (k88, -20833334), (k0, -148809524), (k25, -1000000000)], 4⟩
private def row1321 : Row := ⟨[(k87, -1000000000), (k88, -62500000), (k0, -148809524), (k26, -1000000000)], 2⟩
private def row1323 : Row := ⟨[(k87, -1000000000), (k88, -104166667), (k0, -148809524), (k27, -1000000000)], 4⟩
private def row1325 : Row := ⟨[(k87, -1000000000), (k88, -145833334), (k0, -148809524), (k28, -1000000000)], 4⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -187500000), (k0, -148809524), (k29, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -229166667), (k0, -148809524), (k30, -1000000000)], 4⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -270833334), (k0, -148809524), (k31, -1000000000)], 4⟩
private def row1352 : Row := ⟨[(k87, 1000000000), (k88, 729166666), (k18, -1000000000)], 2⟩
private def row1354 : Row := ⟨[(k87, 1000000000), (k88, 770833333), (k19, -1000000000)], 2⟩
private def row1356 : Row := ⟨[(k87, 1000000000), (k88, 812500000), (k20, -1000000000)], 0⟩
private def row1358 : Row := ⟨[(k87, 1000000000), (k88, 854166666), (k21, -1000000000)], 2⟩
private def row1360 : Row := ⟨[(k87, 1000000000), (k88, 895833333), (k22, -1000000000)], 2⟩
private def row1362 : Row := ⟨[(k87, 1000000000), (k88, 937500000), (k23, -1000000000)], 0⟩
private def row1364 : Row := ⟨[(k87, 1000000000), (k88, 979166666), (k24, -1000000000)], 2⟩
private def row1366 : Row := ⟨[(k89, 1000000000), (k90, 20833333), (k1, -1000000000)], 2⟩
private def row1368 : Row := ⟨[(k89, 1000000000), (k90, 62500000), (k2, -1000000000)], 0⟩
private def row1370 : Row := ⟨[(k89, 1000000000), (k90, 104166666), (k3, -1000000000)], 2⟩
private def row1372 : Row := ⟨[(k89, 1000000000), (k90, 145833333), (k4, -1000000000)], 2⟩
private def row1374 : Row := ⟨[(k89, 1000000000), (k90, 187500000), (k5, -1000000000)], 0⟩
private def row1376 : Row := ⟨[(k89, 1000000000), (k90, 229166666), (k6, -1000000000)], 2⟩
private def row1378 : Row := ⟨[(k89, 1000000000), (k90, 270833333), (k7, -1000000000)], 2⟩
private def row1380 : Row := ⟨[(k89, 1000000000), (k90, 312500000), (k8, -1000000000)], 0⟩
private def row1399 : Row := ⟨[(k89, -1000000000), (k90, -687500000), (k0, -261420172), (k41, -1000000000)], 2⟩
private def row1401 : Row := ⟨[(k89, -1000000000), (k90, -729166667), (k0, -261420172), (k42, -1000000000)], 4⟩
private def row1403 : Row := ⟨[(k89, -1000000000), (k90, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1405 : Row := ⟨[(k89, -1000000000), (k90, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(17344719, row11), (100000000, row16), (4889363, row1319), (4889363, row1321), (4889363, row1323), (4889363, row1325), (4889363, row1327), (4889363, row1329), (4889363, row1331), (4889363, row1352), (4889363, row1354), (4889363, row1356), (4889363, row1358), (4889363, row1360), (4889363, row1362), (4889363, row1364), (4889363, row1366), (4889363, row1368), (4889363, row1370), (4889363, row1372), (4889363, row1374), (4889363, row1376), (4889363, row1378), (4889363, row1380), (4889363, row1399), (4889363, row1401), (4889363, row1403), (4889363, row1405), (4889363, row1407), (4889363, row1409), (4889363, row1411), (4889363, row1413)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -839034465027045977520 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case47

namespace AmbidextrousSofa.Terminals.Case50
open AmbidextrousSofa.IntegerDual

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def k0 : Key := .root
private def k1 : Key := .left k0
private def k2 : Key := .right k0
private def k3 : Key := .left k1
private def k4 : Key := .right k1
private def k5 : Key := .left k2
private def k6 : Key := .right k2
private def k7 : Key := .left k3
private def k8 : Key := .right k3
private def k9 : Key := .left k4
private def k10 : Key := .right k4
private def k11 : Key := .left k5
private def k12 : Key := .right k5
private def k13 : Key := .left k6
private def k14 : Key := .right k6
private def k15 : Key := .left k7
private def k16 : Key := .right k7
private def k17 : Key := .left k8
private def k18 : Key := .right k8
private def k19 : Key := .left k9
private def k20 : Key := .right k9
private def k21 : Key := .left k10
private def k22 : Key := .right k10
private def k23 : Key := .left k11
private def k24 : Key := .right k11
private def k25 : Key := .left k12
private def k26 : Key := .right k12
private def k27 : Key := .left k13
private def k28 : Key := .right k13
private def k29 : Key := .left k14
private def k30 : Key := .right k14
private def k31 : Key := .left k15
private def k32 : Key := .right k15
private def k33 : Key := .left k16
private def k34 : Key := .right k16
private def k35 : Key := .left k17
private def k36 : Key := .right k17
private def k37 : Key := .left k18
private def k38 : Key := .right k18
private def k39 : Key := .left k19
private def k40 : Key := .right k19
private def k41 : Key := .left k20
private def k42 : Key := .right k20
private def k43 : Key := .left k21
private def k44 : Key := .right k21
private def k45 : Key := .left k22
private def k46 : Key := .right k22
private def k47 : Key := .left k23
private def k48 : Key := .right k23
private def k49 : Key := .left k24
private def k50 : Key := .right k24
private def k51 : Key := .left k25
private def k52 : Key := .right k25
private def k53 : Key := .left k26
private def k54 : Key := .right k26
private def k55 : Key := .left k27
private def k56 : Key := .right k27
private def k57 : Key := .left k28
private def k58 : Key := .right k28
private def k59 : Key := .left k29
private def k60 : Key := .right k29
private def k61 : Key := .left k30
private def k62 : Key := .right k30
private def k63 : Key := .left k31
private def k64 : Key := .right k31
private def k65 : Key := .left k32
private def k66 : Key := .right k32
private def k67 : Key := .left k33
private def k68 : Key := .right k33
private def k69 : Key := .left k34
private def k70 : Key := .right k34
private def k71 : Key := .left k35
private def k72 : Key := .right k35
private def k73 : Key := .left k36
private def k74 : Key := .right k36
private def k75 : Key := .left k37
private def k76 : Key := .right k37
private def k77 : Key := .left k38
private def k78 : Key := .right k38
private def k79 : Key := .left k39
private def k80 : Key := .right k39
private def k81 : Key := .left k40
private def k82 : Key := .right k40
private def k83 : Key := .left k41
private def k84 : Key := .right k41
private def k85 : Key := .left k42
private def k86 : Key := .right k42
private def k87 : Key := .left k43
private def k88 : Key := .right k43
private def k89 : Key := .left k44
private def k90 : Key := .right k44
private def k91 : Key := .left k45
private def k92 : Key := .right k45
private def k93 : Key := .left k46
private def k94 : Key := .right k46

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero))))))

private def row25 : Row := ⟨[(k0, 451912000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 319420736⟩
private def row222 : Row := ⟨[(k55, 1122241086), (k2, -1000000000)], 31833619⟩
private def row224 : Row := ⟨[(k55, 1122241086), (k3, -1000000000)], 53056030⟩
private def row270 : Row := ⟨[(k57, 1177777777), (k1, -1000000000)], 12962965⟩
private def row317 : Row := ⟨[(k58, 1892857142), (k24, -1000000000)], 33482145⟩
private def row465 : Row := ⟨[(k64, 1420168067), (k23, -1000000000)], 63025213⟩
private def row515 : Row := ⟨[(k66, 1408333333), (k23, -1000000000)], 61979169⟩
private def row572 : Row := ⟨[(k69, 1640588235), (k2, -1000000000)], 81286767⟩
private def row609 : Row := ⟨[(k70, 1261420171), (k20, -1000000000)], 144165538⟩
private def row722 : Row := ⟨[(k75, 1408333333), (k26, -1000000000)], 61979169⟩
private def row772 : Row := ⟨[(k77, 1420168067), (k26, -1000000000)], 63025213⟩
private def row817 : Row := ⟨[(k78, 1408333333), (k48, -1000000000)], 20659725⟩
private def row920 : Row := ⟨[(k83, 1892857142), (k25, -1000000000)], 33482145⟩
private def row965 : Row := ⟨[(k84, 1177777777), (k47, -1000000000)], 38888891⟩
private def row967 : Row := ⟨[(k84, 1177777777), (k48, -1000000000)], 12962965⟩
private def row1013 : Row := ⟨[(k86, 1122241086), (k46, -1000000000)], 53056030⟩
private def row1015 : Row := ⟨[(k86, 1122241086), (k47, -1000000000)], 31833619⟩
private def row1395 : Row := ⟨[(k56, 2203333333), (k76, 1420168067), (k0, -1000000000)], 4⟩
private def row1397 : Row := ⟨[(k56, 2203333333), (k78, 1408333333), (k0, -1000000000)], 4⟩
private def row1424 : Row := ⟨[(k57, 1177777777), (k83, 1892857142), (k0, -1000000000)], 4⟩
private def row1425 : Row := ⟨[(k58, 1892857142), (k84, 1177777777), (k0, -1000000000)], 4⟩
private def row1490 : Row := ⟨[(k63, 1408333333), (k83, 1892857142), (k0, -1000000000)], 4⟩
private def row1492 : Row := ⟨[(k63, 1408333333), (k85, 2203333333), (k0, -1000000000)], 4⟩
private def row1514 : Row := ⟨[(k65, 1420168067), (k85, 2203333333), (k0, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1579 : Row := ⟨[(k93, -1000000000), (k94, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1581 : Row := ⟨[(k93, -1000000000), (k94, -312500000), (k0, -197802198), (k32, -1000000000)], 2⟩
private def row1596 : Row := ⟨[(k93, 1000000000), (k94, 645833333), (k16, -1000000000)], 2⟩
private def row1598 : Row := ⟨[(k93, 1000000000), (k94, 687500000), (k17, -1000000000)], 0⟩
private def row1600 : Row := ⟨[(k93, 1000000000), (k94, 729166666), (k18, -1000000000)], 2⟩
private def row1602 : Row := ⟨[(k93, 1000000000), (k94, 770833333), (k19, -1000000000)], 2⟩
private def row1604 : Row := ⟨[(k93, 1000000000), (k94, 812500000), (k20, -1000000000)], 0⟩
private def row1606 : Row := ⟨[(k93, 1000000000), (k94, 854166666), (k21, -1000000000)], 2⟩
private def row1608 : Row := ⟨[(k93, 1000000000), (k94, 895833333), (k22, -1000000000)], 2⟩
private def row1742 : Row := ⟨[(k0, -216082087), (k55, -1024828285), (k37, -1000000000), (k56, -191253802)], -308162298⟩
private def row1744 : Row := ⟨[(k0, -1183102198), (k55, -21001179), (k39, -1000000000), (k56, -2162101020)], -764391108⟩
private def row1765 : Row := ⟨[(k0, -211665133), (k57, -1121963312), (k36, -1000000000), (k58, -89701822)], -314906908⟩
private def row1766 : Row := ⟨[(k0, -522707171), (k57, -609658779), (k37, -1000000000), (k58, -913048393)], -494656609⟩
private def row1767 : Row := ⟨[(k0, -847353190), (k57, -74947689), (k38, -1000000000), (k58, -1772405501)], -669265001⟩
private def row1835 : Row := ⟨[(k0, -410610598), (k63, -1137338939), (k34, -1000000000), (k64, -273271659)], -408238455⟩
private def row1860 : Row := ⟨[(k0, -411483679), (k65, -378041380), (k35, -1000000000), (k66, -1033442299)], -494197173⟩
private def row1861 : Row := ⟨[(k0, -408336469), (k65, -376279), (k36, -1000000000), (k66, -1407960191)], -516429730⟩
private def row1906 : Row := ⟨[(k0, -507112580), (k69, -1063064409), (k33, -1000000000), (k70, -444048171)], -432276082⟩
private def row1982 : Row := ⟨[(k0, -408336469), (k75, -1407960191), (k13, -1000000000), (k76, -376279)], -516429730⟩
private def row1983 : Row := ⟨[(k0, -411483679), (k75, -1033442299), (k14, -1000000000), (k76, -378041380)], -494197173⟩
private def row2008 : Row := ⟨[(k0, -410610598), (k77, -273271659), (k15, -1000000000), (k78, -1137338939)], -408238455⟩
private def row2009 : Row := ⟨[(k0, -408333334), (k78, -1408333334), (k16, -1000000000)], -351215273⟩
private def row2076 : Row := ⟨[(k0, -847353190), (k83, -1772405501), (k11, -1000000000), (k84, -74947689)], -669265001⟩
private def row2077 : Row := ⟨[(k0, -522707171), (k83, -913048393), (k12, -1000000000), (k84, -609658779)], -494656609⟩
private def row2078 : Row := ⟨[(k0, -211665133), (k83, -89701822), (k13, -1000000000), (k84, -1121963312)], -314906908⟩
private def row2099 : Row := ⟨[(k0, -1183102198), (k85, -2162101020), (k10, -1000000000), (k86, -21001179)], -764391108⟩
private def row2101 : Row := ⟨[(k0, -216082087), (k85, -191253802), (k12, -1000000000), (k86, -1024828285)], -308162298⟩

def weights : Dual := [(100000000, row25), (1466760, row222), (1825093, row224), (4166667, row270), (4166667, row317), (801759, row465), (3364908, row515), (2699907, row572), (1466760, row609), (3364908, row722), (801759, row772), (2779860, row817), (4166667, row920), (2607177, row965), (1386807, row967), (1825093, row1013), (1559489, row1015), (1109227, row1395), (3284955, row1397), (109855, row1424), (229975, row1425), (71139, row1490), (3293769, row1492), (1109227, row1514), (4166667, row1571), (4166667, row1573), (4166667, row1575), (4166667, row1577), (4166667, row1579), (4166667, row1581), (1466760, row1596), (4166667, row1598), (4166667, row1600), (4166667, row1602), (2699907, row1604), (4166667, row1606), (4166667, row1608), (3519368, row1742), (4166667, row1744), (3859199, row1765), (647299, row1766), (4166667, row1767), (4166667, row1835), (4166667, row1860), (307468, row1861), (4166667, row1906), (307468, row1982), (4166667, row1983), (4166667, row2008), (2699907, row2009), (4166667, row2076), (545755, row2077), (3859199, row2078), (4166667, row2099), (3620911, row2101)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -217269004777954234364 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case50
