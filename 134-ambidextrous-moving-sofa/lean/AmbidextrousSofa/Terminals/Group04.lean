import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.Terminals.Case51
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-28122) (-10025) .zero .zero) .zero))))))

private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row124 : Row := ⟨[(k51, 1038787878), (k3, -1000000000)], 29292932⟩
private def row126 : Row := ⟨[(k51, 1038787878), (k4, -1000000000)], 41010104⟩
private def row128 : Row := ⟨[(k51, 1038787878), (k5, -1000000000)], 52727275⟩
private def row176 : Row := ⟨[(k53, 1072874493), (k4, -1000000000)], 56680164⟩
private def row220 : Row := ⟨[(k55, 1122241086), (k1, -1000000000)], 10611208⟩
private def row222 : Row := ⟨[(k55, 1122241086), (k2, -1000000000)], 31833619⟩
private def row274 : Row := ⟨[(k57, 1177777777), (k3, -1000000000)], 64814817⟩
private def row320 : Row := ⟨[(k59, 1261420171), (k1, -1000000000)], 16018395⟩
private def row417 : Row := ⟨[(k62, 1520833333), (k24, -1000000000)], 23871530⟩
private def row820 : Row := ⟨[(k79, 1520833333), (k25, -1000000000)], 23871530⟩
private def row913 : Row := ⟨[(k82, 1261420171), (k46, -1000000000)], 80091967⟩
private def row965 : Row := ⟨[(k84, 1177777777), (k47, -1000000000)], 38888891⟩
private def row967 : Row := ⟨[(k84, 1177777777), (k48, -1000000000)], 12962965⟩
private def row1011 : Row := ⟨[(k86, 1122241086), (k45, -1000000000)], 74278441⟩
private def row1015 : Row := ⟨[(k86, 1122241086), (k47, -1000000000)], 31833619⟩
private def row1063 : Row := ⟨[(k88, 1072874493), (k46, -1000000000)], 40485832⟩
private def row1111 : Row := ⟨[(k90, 1038787878), (k45, -1000000000)], 41010104⟩
private def row1118 : Row := ⟨[(k51, 3693965517), (k49, -10025000000)], 2⟩
private def row1148 : Row := ⟨[(k49, 107990452), (k53, 194148971), (k51, -299600283)], 6⟩
private def row1185 : Row := ⟨[(k52, 3693965517), (k50, -10025000000)], 2⟩
private def row1190 : Row := ⟨[(k64, 219777970), (k60, 225465995), (k62, -444364496)], 6⟩
private def row1191 : Row := ⟨[(k62, 466218487), (k58, 292928921), (k60, -756818978)], 6⟩
private def row1195 : Row := ⟨[(k54, 17719019396), (k50, 9855756106), (k52, -27343040590)], 6⟩
private def row1221 : Row := ⟨[(k87, 2760416666), (k89, -3693965518)], 4⟩
private def row1227 : Row := ⟨[(k79, 466218487), (k83, 292928921), (k81, -756818978)], 6⟩
private def row1230 : Row := ⟨[(k85, 2166136254), (k89, 2251779813), (k87, -4396518798)], 6⟩
private def row1291 : Row := ⟨[(k52, 3693965517), (k76, 1420168067), (k0, -1000000000)], 4⟩
private def row1337 : Row := ⟨[(k56, 2203333333), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1350 : Row := ⟨[(k57, 1177777777), (k75, 1408333333), (k0, -1000000000)], 4⟩
private def row1364 : Row := ⟨[(k57, 1177777777), (k89, 3693965517), (k0, -1000000000)], 4⟩
private def row1410 : Row := ⟨[(k63, 1408333333), (k75, 1408333333), (k0, -1000000000)], 4⟩
private def row1415 : Row := ⟨[(k64, 1420168067), (k80, 1327272727), (k0, -1000000000)], 4⟩
private def row1416 : Row := ⟨[(k63, 1408333333), (k81, 1640588235), (k0, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -312500000), (k0, -197802198), (k32, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 687500000), (k17, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1526 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1528 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1544 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1546 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1548 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1550 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1552 : Row := ⟨[(k93, 1000000000), (k94, 395833333), (k10, -1000000000)], 2⟩
private def row1554 : Row := ⟨[(k93, 1000000000), (k94, 437500000), (k11, -1000000000)], 0⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -604166667), (k0, -38787879), (k39, -1000000000)], 4⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -38787879), (k40, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -38787879), (k41, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -38787879), (k42, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -38787879), (k43, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -38787879), (k44, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -38787879), (k45, -1000000000)], 4⟩
private def row1660 : Row := ⟨[(k0, -89400963), (k51, -1018986470), (k37, -1000000000), (k52, -70414493)], -160439505⟩
private def row1683 : Row := ⟨[(k0, -78609836), (k53, -1069228185), (k36, -1000000000), (k54, -9381652)], -187690708⟩
private def row1706 : Row := ⟨[(k0, -125286517), (k55, -1119079741), (k35, -1000000000), (k56, -6206776)], -223470861⟩
private def row1707 : Row := ⟨[(k0, -244558773), (k55, -995267711), (k36, -1000000000), (k56, -249291063)], -269584316⟩
private def row1729 : Row := ⟨[(k0, -178147666), (k57, -1177168552), (k34, -1000000000), (k58, -979115)], -246345988⟩
private def row1752 : Row := ⟨[(k0, -261861976), (k59, -1259950376), (k33, -1000000000), (k60, -1911600)], -272275090⟩
private def row1805 : Row := ⟨[(k0, -418767684), (k63, -166645687), (k38, -1000000000), (k64, -1252121997)], -396961778⟩
private def row1806 : Row := ⟨[(k0, -420093696), (k63, -8850220), (k39, -1000000000), (k64, -1411243476)], -396811504⟩
private def row1946 : Row := ⟨[(k0, -409590120), (k75, -1258775812), (k11, -1000000000), (k76, -150814309)], -395245522⟩
private def row1999 : Row := ⟨[(k0, -335745069), (k79, -66568397), (k16, -1000000000), (k80, -1269176673)], -304412423⟩
private def row2023 : Row := ⟨[(k0, -261861976), (k81, -1911600), (k16, -1000000000), (k82, -1259950376)], -272275090⟩
private def row2042 : Row := ⟨[(k0, -581153802), (k83, -1067760064), (k11, -1000000000), (k84, -513393739)], -404198241⟩
private def row2046 : Row := ⟨[(k0, -178147666), (k83, -979115), (k15, -1000000000), (k84, -1177168552)], -246345988⟩
private def row2069 : Row := ⟨[(k0, -125286517), (k85, -6206776), (k14, -1000000000), (k86, -1119079741)], -223470861⟩
private def row2092 : Row := ⟨[(k0, -78609836), (k87, -9381652), (k13, -1000000000), (k88, -1069228185)], -187690708⟩
private def row2115 : Row := ⟨[(k0, -89400963), (k89, -70414493), (k12, -1000000000), (k90, -1018986470)], -160439505⟩

def weights : Dual := [(24074701, row17), (100000000, row18), (797412, row124), (2492046, row126), (5169779, row128), (2677733, row176), (6024, row220), (5169779, row222), (4372367, row274), (5163755, row320), (24457, row417), (24457, row820), (17570, row913), (73397, row965), (5169779, row967), (58834, row1011), (5096382, row1015), (5152209, row1063), (5071233, row1111), (145921, row1118), (13546203, row1148), (2679, row1185), (101835, row1190), (17280, row1191), (2725, row1195), (41163, row1221), (653410, row1227), (14813, row1230), (116038, row1291), (17190, row1337), (664058, row1350), (130680, row1364), (312593, row1410), (4910216, row1415), (301465, row1416), (5145322, row1487), (5169779, row1489), (5169779, row1491), (5169779, row1493), (5169779, row1495), (5169779, row1497), (5169779, row1499), (5169779, row1501), (5169779, row1518), (5169779, row1520), (5169779, row1522), (5169779, row1524), (5169779, row1526), (5169779, row1528), (5169779, row1530), (5145322, row1532), (5169779, row1544), (5169779, row1546), (5169779, row1548), (5169779, row1550), (5169779, row1552), (3902574, row1554), (3862862, row1563), (5169779, row1565), (5169779, row1567), (5169779, row1569), (5169779, row1571), (5169779, row1573), (39712, row1575), (5169779, row1660), (5146566, row1683), (5169779, row1706), (23213, row1707), (5169779, row1729), (5169779, row1752), (5169779, row1805), (370254, row1806), (1092689, row1946), (5134979, row1999), (34800, row2023), (174516, row2042), (5169779, row2046), (5169779, row2069), (5169779, row2092), (5169779, row2115)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -139353941170448486561 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case51

namespace AmbidextrousSofa.Terminals.Case52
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-38867) (-28121) .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row13 : Row := ⟨[(k0, 55936000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 168949856⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row96 : Row := ⟨[(k49, 1005012531), (k14, -1000000000)], 56390980⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1415 : Row := ⟨[(k89, -1000000000), (k90, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1417 : Row := ⟨[(k89, -1000000000), (k90, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1419 : Row := ⟨[(k89, -1000000000), (k90, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1421 : Row := ⟨[(k89, -1000000000), (k90, -312500000), (k0, -197802198), (k32, -1000000000)], 2⟩
private def row1423 : Row := ⟨[(k89, -1000000000), (k90, -354166667), (k0, -197802198), (k33, -1000000000)], 4⟩
private def row1425 : Row := ⟨[(k89, -1000000000), (k90, -395833334), (k0, -197802198), (k34, -1000000000)], 4⟩
private def row1434 : Row := ⟨[(k89, 1000000000), (k90, 604166666), (k15, -1000000000)], 2⟩
private def row1436 : Row := ⟨[(k89, 1000000000), (k90, 645833333), (k16, -1000000000)], 2⟩
private def row1438 : Row := ⟨[(k89, 1000000000), (k90, 687500000), (k17, -1000000000)], 0⟩
private def row1440 : Row := ⟨[(k89, 1000000000), (k90, 729166666), (k18, -1000000000)], 2⟩
private def row1442 : Row := ⟨[(k89, 1000000000), (k90, 770833333), (k19, -1000000000)], 2⟩
private def row1444 : Row := ⟨[(k89, 1000000000), (k90, 812500000), (k20, -1000000000)], 0⟩
private def row1446 : Row := ⟨[(k89, 1000000000), (k90, 854166666), (k21, -1000000000)], 2⟩
private def row1448 : Row := ⟨[(k89, 1000000000), (k90, 895833333), (k22, -1000000000)], 2⟩
private def row1450 : Row := ⟨[(k89, 1000000000), (k90, 937500000), (k23, -1000000000)], 0⟩
private def row1452 : Row := ⟨[(k89, 1000000000), (k90, 979166666), (k24, -1000000000)], 2⟩
private def row1454 : Row := ⟨[(k91, 1000000000), (k92, 20833333), (k1, -1000000000)], 2⟩
private def row1456 : Row := ⟨[(k91, 1000000000), (k92, 62500000), (k2, -1000000000)], 0⟩
private def row1458 : Row := ⟨[(k91, 1000000000), (k92, 104166666), (k3, -1000000000)], 2⟩
private def row1460 : Row := ⟨[(k91, 1000000000), (k92, 145833333), (k4, -1000000000)], 2⟩
private def row1462 : Row := ⟨[(k91, 1000000000), (k92, 187500000), (k5, -1000000000)], 0⟩
private def row1464 : Row := ⟨[(k91, 1000000000), (k92, 229166666), (k6, -1000000000)], 2⟩
private def row1466 : Row := ⟨[(k91, 1000000000), (k92, 270833333), (k7, -1000000000)], 2⟩
private def row1468 : Row := ⟨[(k91, 1000000000), (k92, 312500000), (k8, -1000000000)], 0⟩
private def row1470 : Row := ⟨[(k91, 1000000000), (k92, 354166666), (k9, -1000000000)], 2⟩
private def row1472 : Row := ⟨[(k91, 1000000000), (k92, 395833333), (k10, -1000000000)], 2⟩
private def row1474 : Row := ⟨[(k91, 1000000000), (k92, 437500000), (k11, -1000000000)], 0⟩
private def row1481 : Row := ⟨[(k91, -1000000000), (k92, -562500000), (k0, -72874494), (k38, -1000000000)], 2⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -604166667), (k0, -72874494), (k39, -1000000000)], 4⟩
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -645833334), (k0, -72874494), (k40, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -687500000), (k0, -72874494), (k41, -1000000000)], 2⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -729166667), (k0, -72874494), (k42, -1000000000)], 4⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -770833334), (k0, -72874494), (k43, -1000000000)], 4⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -812500000), (k0, -72874494), (k44, -1000000000)], 2⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -854166667), (k0, -72874494), (k45, -1000000000)], 4⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -895833334), (k0, -72874494), (k46, -1000000000)], 4⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -937500000), (k0, -72874494), (k47, -1000000000)], 2⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -979166667), (k0, -72874494), (k48, -1000000000)], 4⟩

def weights : Dual := [(65314042, row13), (100000000, row16), (6888085, row96), (6888085, row1407), (6888085, row1409), (6888085, row1411), (6888085, row1413), (6888085, row1415), (6888085, row1417), (6888085, row1419), (6888085, row1421), (6888085, row1423), (6888085, row1425), (6888085, row1434), (6888085, row1436), (6888085, row1438), (6888085, row1440), (6888085, row1442), (6888085, row1444), (6888085, row1446), (6888085, row1448), (6888085, row1450), (6888085, row1452), (6888085, row1454), (6888085, row1456), (6888085, row1458), (6888085, row1460), (6888085, row1462), (6888085, row1464), (6888085, row1466), (6888085, row1468), (6888085, row1470), (6888085, row1472), (6888085, row1474), (6888085, row1481), (6888085, row1483), (6888085, row1485), (6888085, row1487), (6888085, row1489), (6888085, row1491), (6888085, row1493), (6888085, row1495), (6888085, row1497), (6888085, row1499), (6888085, row1501)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -262763711396855376270 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case52

namespace AmbidextrousSofa.Terminals.Case53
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-47931) (-38866) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1335 : Row := ⟨[(k87, -1000000000), (k88, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1337 : Row := ⟨[(k87, -1000000000), (k88, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1339 : Row := ⟨[(k87, -1000000000), (k88, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1341 : Row := ⟨[(k87, -1000000000), (k88, -312500000), (k0, -197802198), (k32, -1000000000)], 2⟩
private def row1343 : Row := ⟨[(k87, -1000000000), (k88, -354166667), (k0, -197802198), (k33, -1000000000)], 4⟩
private def row1345 : Row := ⟨[(k87, -1000000000), (k88, -395833334), (k0, -197802198), (k34, -1000000000)], 4⟩
private def row1354 : Row := ⟨[(k87, 1000000000), (k88, 604166666), (k15, -1000000000)], 2⟩
private def row1356 : Row := ⟨[(k87, 1000000000), (k88, 645833333), (k16, -1000000000)], 2⟩
private def row1358 : Row := ⟨[(k87, 1000000000), (k88, 687500000), (k17, -1000000000)], 0⟩
private def row1360 : Row := ⟨[(k87, 1000000000), (k88, 729166666), (k18, -1000000000)], 2⟩
private def row1362 : Row := ⟨[(k87, 1000000000), (k88, 770833333), (k19, -1000000000)], 2⟩
private def row1364 : Row := ⟨[(k87, 1000000000), (k88, 812500000), (k20, -1000000000)], 0⟩
private def row1366 : Row := ⟨[(k87, 1000000000), (k88, 854166666), (k21, -1000000000)], 2⟩
private def row1368 : Row := ⟨[(k87, 1000000000), (k88, 895833333), (k22, -1000000000)], 2⟩
private def row1370 : Row := ⟨[(k87, 1000000000), (k88, 937500000), (k23, -1000000000)], 0⟩
private def row1372 : Row := ⟨[(k87, 1000000000), (k88, 979166666), (k24, -1000000000)], 2⟩
private def row1374 : Row := ⟨[(k89, 1000000000), (k90, 20833333), (k1, -1000000000)], 2⟩
private def row1376 : Row := ⟨[(k89, 1000000000), (k90, 62500000), (k2, -1000000000)], 0⟩
private def row1378 : Row := ⟨[(k89, 1000000000), (k90, 104166666), (k3, -1000000000)], 2⟩
private def row1380 : Row := ⟨[(k89, 1000000000), (k90, 145833333), (k4, -1000000000)], 2⟩
private def row1382 : Row := ⟨[(k89, 1000000000), (k90, 187500000), (k5, -1000000000)], 0⟩
private def row1384 : Row := ⟨[(k89, 1000000000), (k90, 229166666), (k6, -1000000000)], 2⟩
private def row1386 : Row := ⟨[(k89, 1000000000), (k90, 270833333), (k7, -1000000000)], 2⟩
private def row1388 : Row := ⟨[(k89, 1000000000), (k90, 312500000), (k8, -1000000000)], 0⟩
private def row1390 : Row := ⟨[(k89, 1000000000), (k90, 354166666), (k9, -1000000000)], 2⟩
private def row1392 : Row := ⟨[(k89, 1000000000), (k90, 395833333), (k10, -1000000000)], 2⟩
private def row1403 : Row := ⟨[(k89, -1000000000), (k90, -604166667), (k0, -108932462), (k39, -1000000000)], 4⟩
private def row1405 : Row := ⟨[(k89, -1000000000), (k90, -645833334), (k0, -108932462), (k40, -1000000000)], 4⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -687500000), (k0, -108932462), (k41, -1000000000)], 2⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -729166667), (k0, -108932462), (k42, -1000000000)], 4⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -770833334), (k0, -108932462), (k43, -1000000000)], 4⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -812500000), (k0, -108932462), (k44, -1000000000)], 2⟩
private def row1415 : Row := ⟨[(k89, -1000000000), (k90, -854166667), (k0, -108932462), (k45, -1000000000)], 4⟩
private def row1417 : Row := ⟨[(k89, -1000000000), (k90, -895833334), (k0, -108932462), (k46, -1000000000)], 4⟩
private def row1419 : Row := ⟨[(k89, -1000000000), (k90, -937500000), (k0, -108932462), (k47, -1000000000)], 2⟩
private def row1421 : Row := ⟨[(k89, -1000000000), (k90, -979166667), (k0, -108932462), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row15), (21656575, row16), (5069024, row1327), (5069024, row1329), (5069024, row1331), (5069024, row1333), (5069024, row1335), (5069024, row1337), (5069024, row1339), (5069024, row1341), (5069024, row1343), (5069024, row1345), (5069024, row1354), (5069024, row1356), (5069024, row1358), (5069024, row1360), (5069024, row1362), (5069024, row1364), (5069024, row1366), (5069024, row1368), (5069024, row1370), (5069024, row1372), (5069024, row1374), (5069024, row1376), (5069024, row1378), (5069024, row1380), (5069024, row1382), (5069024, row1384), (5069024, row1386), (5069024, row1388), (5069024, row1390), (5069024, row1392), (5069024, row1403), (5069024, row1405), (5069024, row1407), (5069024, row1409), (5069024, row1411), (5069024, row1413), (5069024, row1415), (5069024, row1417), (5069024, row1419), (5069024, row1421)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -476303324802762044288 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case53

namespace AmbidextrousSofa.Terminals.Case54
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-56548) (-47930) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row19 : Row := ⟨[(k0, 253924000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 238245656⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1247 : Row := ⟨[(k85, -1000000000), (k86, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -312500000), (k0, -197802198), (k32, -1000000000)], 2⟩
private def row1274 : Row := ⟨[(k85, 1000000000), (k86, 604166666), (k15, -1000000000)], 2⟩
private def row1276 : Row := ⟨[(k85, 1000000000), (k86, 645833333), (k16, -1000000000)], 2⟩
private def row1278 : Row := ⟨[(k85, 1000000000), (k86, 687500000), (k17, -1000000000)], 0⟩
private def row1280 : Row := ⟨[(k85, 1000000000), (k86, 729166666), (k18, -1000000000)], 2⟩
private def row1282 : Row := ⟨[(k85, 1000000000), (k86, 770833333), (k19, -1000000000)], 2⟩
private def row1284 : Row := ⟨[(k85, 1000000000), (k86, 812500000), (k20, -1000000000)], 0⟩
private def row1286 : Row := ⟨[(k85, 1000000000), (k86, 854166666), (k21, -1000000000)], 2⟩
private def row1288 : Row := ⟨[(k85, 1000000000), (k86, 895833333), (k22, -1000000000)], 2⟩
private def row1290 : Row := ⟨[(k85, 1000000000), (k86, 937500000), (k23, -1000000000)], 0⟩
private def row1292 : Row := ⟨[(k85, 1000000000), (k86, 979166666), (k24, -1000000000)], 2⟩
private def row1294 : Row := ⟨[(k87, 1000000000), (k88, 20833333), (k1, -1000000000)], 2⟩
private def row1296 : Row := ⟨[(k87, 1000000000), (k88, 62500000), (k2, -1000000000)], 0⟩
private def row1298 : Row := ⟨[(k87, 1000000000), (k88, 104166666), (k3, -1000000000)], 2⟩
private def row1300 : Row := ⟨[(k87, 1000000000), (k88, 145833333), (k4, -1000000000)], 2⟩
private def row1302 : Row := ⟨[(k87, 1000000000), (k88, 187500000), (k5, -1000000000)], 0⟩
private def row1304 : Row := ⟨[(k87, 1000000000), (k88, 229166666), (k6, -1000000000)], 2⟩
private def row1306 : Row := ⟨[(k87, 1000000000), (k88, 270833333), (k7, -1000000000)], 2⟩
private def row1325 : Row := ⟨[(k87, -1000000000), (k88, -645833334), (k0, -148809524), (k40, -1000000000)], 4⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -687500000), (k0, -148809524), (k41, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -729166667), (k0, -148809524), (k42, -1000000000)], 4⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -770833334), (k0, -148809524), (k43, -1000000000)], 4⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -812500000), (k0, -148809524), (k44, -1000000000)], 2⟩
private def row1335 : Row := ⟨[(k87, -1000000000), (k88, -854166667), (k0, -148809524), (k45, -1000000000)], 4⟩
private def row1337 : Row := ⟨[(k87, -1000000000), (k88, -895833334), (k0, -148809524), (k46, -1000000000)], 4⟩
private def row1339 : Row := ⟨[(k87, -1000000000), (k88, -937500000), (k0, -148809524), (k47, -1000000000)], 2⟩
private def row1341 : Row := ⟨[(k87, -1000000000), (k88, -979166667), (k0, -148809524), (k48, -1000000000)], 4⟩

def weights : Dual := [(48585016, row16), (100000000, row19), (12382084, row44), (18573127, row1247), (6191042, row1249), (6191042, row1251), (6191042, row1253), (6191042, row1255), (6191042, row1257), (6191042, row1259), (6191042, row1261), (6191042, row1274), (6191042, row1276), (6191042, row1278), (6191042, row1280), (6191042, row1282), (6191042, row1284), (6191042, row1286), (6191042, row1288), (6191042, row1290), (6191042, row1292), (18573127, row1294), (6191042, row1296), (6191042, row1298), (6191042, row1300), (6191042, row1302), (6191042, row1304), (6191042, row1306), (6191042, row1325), (6191042, row1327), (6191042, row1329), (6191042, row1331), (6191042, row1333), (6191042, row1335), (6191042, row1337), (6191042, row1339), (6191042, row1341)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -780319747825064636838 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case54

namespace AmbidextrousSofa.Terminals.Case55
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-65935) (-56547) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1179 : Row := ⟨[(k83, -1000000000), (k84, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1198 : Row := ⟨[(k83, 1000000000), (k84, 687500000), (k17, -1000000000)], 0⟩
private def row1200 : Row := ⟨[(k83, 1000000000), (k84, 729166666), (k18, -1000000000)], 2⟩
private def row1202 : Row := ⟨[(k83, 1000000000), (k84, 770833333), (k19, -1000000000)], 2⟩
private def row1204 : Row := ⟨[(k83, 1000000000), (k84, 812500000), (k20, -1000000000)], 0⟩
private def row1206 : Row := ⟨[(k83, 1000000000), (k84, 854166666), (k21, -1000000000)], 2⟩
private def row1208 : Row := ⟨[(k83, 1000000000), (k84, 895833333), (k22, -1000000000)], 2⟩
private def row1210 : Row := ⟨[(k83, 1000000000), (k84, 937500000), (k23, -1000000000)], 0⟩
private def row1212 : Row := ⟨[(k83, 1000000000), (k84, 979166666), (k24, -1000000000)], 2⟩
private def row1214 : Row := ⟨[(k85, 1000000000), (k86, 20833333), (k1, -1000000000)], 2⟩
private def row1216 : Row := ⟨[(k85, 1000000000), (k86, 62500000), (k2, -1000000000)], 0⟩
private def row1218 : Row := ⟨[(k85, 1000000000), (k86, 104166666), (k3, -1000000000)], 2⟩
private def row1220 : Row := ⟨[(k85, 1000000000), (k86, 145833333), (k4, -1000000000)], 2⟩
private def row1222 : Row := ⟨[(k85, 1000000000), (k86, 187500000), (k5, -1000000000)], 0⟩
private def row1226 : Row := ⟨[(k85, 1000000000), (k86, 270833333), (k7, -1000000000)], 2⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -729166667), (k0, -197802198), (k42, -1000000000)], 4⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -770833334), (k0, -197802198), (k43, -1000000000)], 4⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -812500000), (k0, -197802198), (k44, -1000000000)], 2⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -854166667), (k0, -197802198), (k45, -1000000000)], 4⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -895833334), (k0, -197802198), (k46, -1000000000)], 4⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -937500000), (k0, -197802198), (k47, -1000000000)], 2⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -979166667), (k0, -197802198), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row16), (45783323, row17), (6074305, row44), (12148610, row1167), (6074305, row1169), (6074305, row1171), (6074305, row1173), (6074305, row1175), (6074305, row1177), (6074305, row1179), (6074305, row1198), (6074305, row1200), (6074305, row1202), (6074305, row1204), (6074305, row1206), (6074305, row1208), (6074305, row1210), (6074305, row1212), (12148610, row1214), (6074305, row1216), (6074305, row1218), (6074305, row1220), (6074305, row1222), (6074305, row1226), (6074305, row1249), (6074305, row1251), (6074305, row1253), (6074305, row1255), (6074305, row1257), (6074305, row1259), (6074305, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -706661678569776325275 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case55

namespace AmbidextrousSofa.Terminals.Case56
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-75000) (-65934) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1179 : Row := ⟨[(k83, -1000000000), (k84, -270833334), (k0, -197802198), (k31, -1000000000)], 4⟩
private def row1198 : Row := ⟨[(k83, 1000000000), (k84, 687500000), (k17, -1000000000)], 0⟩
private def row1200 : Row := ⟨[(k83, 1000000000), (k84, 729166666), (k18, -1000000000)], 2⟩
private def row1202 : Row := ⟨[(k83, 1000000000), (k84, 770833333), (k19, -1000000000)], 2⟩
private def row1204 : Row := ⟨[(k83, 1000000000), (k84, 812500000), (k20, -1000000000)], 0⟩
private def row1206 : Row := ⟨[(k83, 1000000000), (k84, 854166666), (k21, -1000000000)], 2⟩
private def row1208 : Row := ⟨[(k83, 1000000000), (k84, 895833333), (k22, -1000000000)], 2⟩
private def row1210 : Row := ⟨[(k83, 1000000000), (k84, 937500000), (k23, -1000000000)], 0⟩
private def row1212 : Row := ⟨[(k83, 1000000000), (k84, 979166666), (k24, -1000000000)], 2⟩
private def row1214 : Row := ⟨[(k85, 1000000000), (k86, 20833333), (k1, -1000000000)], 2⟩
private def row1216 : Row := ⟨[(k85, 1000000000), (k86, 62500000), (k2, -1000000000)], 0⟩
private def row1218 : Row := ⟨[(k85, 1000000000), (k86, 104166666), (k3, -1000000000)], 2⟩
private def row1220 : Row := ⟨[(k85, 1000000000), (k86, 145833333), (k4, -1000000000)], 2⟩
private def row1222 : Row := ⟨[(k85, 1000000000), (k86, 187500000), (k5, -1000000000)], 0⟩
private def row1224 : Row := ⟨[(k85, 1000000000), (k86, 229166666), (k6, -1000000000)], 2⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -729166667), (k0, -250000000), (k42, -1000000000)], 2⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -770833334), (k0, -250000000), (k43, -1000000000)], 2⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -812500000), (k0, -250000000), (k44, -1000000000)], 0⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -854166667), (k0, -250000000), (k45, -1000000000)], 2⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -895833334), (k0, -250000000), (k46, -1000000000)], 2⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -937500000), (k0, -250000000), (k47, -1000000000)], 0⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -979166667), (k0, -250000000), (k48, -1000000000)], 2⟩

def weights : Dual := [(100000000, row16), (63321655, row18), (6805069, row44), (13610138, row1167), (6805069, row1169), (6805069, row1171), (6805069, row1173), (6805069, row1175), (6805069, row1177), (6805069, row1179), (6805069, row1198), (6805069, row1200), (6805069, row1202), (6805069, row1204), (6805069, row1206), (6805069, row1208), (6805069, row1210), (6805069, row1212), (13610138, row1214), (6805069, row1216), (6805069, row1218), (6805069, row1220), (6805069, row1222), (6805069, row1224), (6805069, row1249), (6805069, row1251), (6805069, row1253), (6805069, row1255), (6805069, row1257), (6805069, row1259), (6805069, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -1050054387383367454290 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case56

namespace AmbidextrousSofa.Terminals.Case57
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 56547 65935 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-76889) (-75000) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row11 : Row := ⟨[(k0, -10060000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 148491096⟩
private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -197802198), (k25, -1000000000)], 4⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -197802198), (k26, -1000000000)], 2⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -197802198), (k27, -1000000000)], 4⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -197802198), (k28, -1000000000)], 4⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -197802198), (k29, -1000000000)], 2⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -197802198), (k30, -1000000000)], 4⟩
private def row1200 : Row := ⟨[(k83, 1000000000), (k84, 729166666), (k18, -1000000000)], 2⟩
private def row1202 : Row := ⟨[(k83, 1000000000), (k84, 770833333), (k19, -1000000000)], 2⟩
private def row1204 : Row := ⟨[(k83, 1000000000), (k84, 812500000), (k20, -1000000000)], 0⟩
private def row1206 : Row := ⟨[(k83, 1000000000), (k84, 854166666), (k21, -1000000000)], 2⟩
private def row1208 : Row := ⟨[(k83, 1000000000), (k84, 895833333), (k22, -1000000000)], 2⟩
private def row1210 : Row := ⟨[(k83, 1000000000), (k84, 937500000), (k23, -1000000000)], 0⟩
private def row1212 : Row := ⟨[(k83, 1000000000), (k84, 979166666), (k24, -1000000000)], 2⟩
private def row1214 : Row := ⟨[(k85, 1000000000), (k86, 20833333), (k1, -1000000000)], 2⟩
private def row1216 : Row := ⟨[(k85, 1000000000), (k86, 62500000), (k2, -1000000000)], 0⟩
private def row1218 : Row := ⟨[(k85, 1000000000), (k86, 104166666), (k3, -1000000000)], 2⟩
private def row1220 : Row := ⟨[(k85, 1000000000), (k86, 145833333), (k4, -1000000000)], 2⟩
private def row1222 : Row := ⟨[(k85, 1000000000), (k86, 187500000), (k5, -1000000000)], 0⟩
private def row1224 : Row := ⟨[(k85, 1000000000), (k86, 229166666), (k6, -1000000000)], 2⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -729166667), (k0, -261420172), (k42, -1000000000)], 4⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(6636349, row11), (100000000, row17), (4443181, row44), (8886362, row1167), (4443181, row1169), (4443181, row1171), (4443181, row1173), (4443181, row1175), (4443181, row1177), (4443181, row1200), (4443181, row1202), (4443181, row1204), (4443181, row1206), (4443181, row1208), (4443181, row1210), (4443181, row1212), (8886362, row1214), (4443181, row1216), (4443181, row1218), (4443181, row1220), (4443181, row1222), (4443181, row1224), (4443181, row1249), (4443181, row1251), (4443181, row1253), (4443181, row1255), (4443181, row1257), (4443181, row1259), (4443181, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -807388554983709051296 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case57

namespace AmbidextrousSofa.Terminals.Case60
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero))))))

private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row20 : Row := ⟨[(k0, 286922000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 250949886⟩
private def row122 : Row := ⟨[(k51, 1038787878), (k2, -1000000000)], 17575760⟩
private def row126 : Row := ⟨[(k51, 1038787878), (k4, -1000000000)], 41010104⟩
private def row174 : Row := ⟨[(k53, 1072874493), (k3, -1000000000)], 40485832⟩
private def row176 : Row := ⟨[(k53, 1072874493), (k4, -1000000000)], 56680164⟩
private def row270 : Row := ⟨[(k57, 1177777777), (k1, -1000000000)], 12962965⟩
private def row272 : Row := ⟨[(k57, 1177777777), (k2, -1000000000)], 38888891⟩
private def row817 : Row := ⟨[(k78, 1408333333), (k48, -1000000000)], 20659725⟩
private def row963 : Row := ⟨[(k84, 1177777777), (k46, -1000000000)], 64814817⟩
private def row965 : Row := ⟨[(k84, 1177777777), (k47, -1000000000)], 38888891⟩
private def row967 : Row := ⟨[(k84, 1177777777), (k48, -1000000000)], 12962965⟩
private def row1061 : Row := ⟨[(k88, 1072874493), (k45, -1000000000)], 56680164⟩
private def row1063 : Row := ⟨[(k88, 1072874493), (k46, -1000000000)], 40485832⟩
private def row1111 : Row := ⟨[(k90, 1038787878), (k45, -1000000000)], 41010104⟩
private def row1118 : Row := ⟨[(k91, 1000000000), (k0, -99750624)], 2⟩
private def row1161 : Row := ⟨[(k92, 1005012531), (k45, -1000000000)], 14619886⟩
private def row1201 : Row := ⟨[(k55, 164588591), (k59, 142394610), (k57, -305686331)], 6⟩
private def row1202 : Row := ⟨[(k57, 122305643), (k61, 194658662), (k59, -315992124)], 6⟩
private def row1203 : Row := ⟨[(k59, 150032550), (k63, 146247550), (k61, -295694873)], 6⟩
private def row1243 : Row := ⟨[(k58, 1153854166), (k54, 983234126), (k56, -2127921627)], 6⟩
private def row1268 : Row := ⟨[(k85, 2203333333), (k87, -2760416667)], 4⟩
private def row1279 : Row := ⟨[(k77, 219777970), (k81, 225465995), (k79, -444364496)], 6⟩
private def row1280 : Row := ⟨[(k79, 466218487), (k83, 292928921), (k81, -756818978)], 6⟩
private def row1318 : Row := ⟨[(k86, 164588591), (k82, 142394610), (k84, -305686331)], 6⟩
private def row1357 : Row := ⟨[(k52, 3693965517), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1362 : Row := ⟨[(k51, 1038787878), (k87, 2760416666), (k0, -1000000000)], 4⟩
private def row1398 : Row := ⟨[(k55, 1122241086), (k79, 1520833333), (k0, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k56, 2203333333), (k90, 1038787878), (k0, -1000000000)], 4⟩
private def row1427 : Row := ⟨[(k58, 1892857142), (k86, 1122241086), (k0, -1000000000)], 4⟩
private def row1440 : Row := ⟨[(k59, 1261420171), (k77, 1420168067), (k0, -1000000000)], 4⟩
private def row1445 : Row := ⟨[(k60, 1640588235), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1452 : Row := ⟨[(k59, 1261420171), (k89, 3693965517), (k0, -1000000000)], 4⟩
private def row1489 : Row := ⟨[(k64, 1420168067), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1579 : Row := ⟨[(k93, -1000000000), (k94, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1581 : Row := ⟨[(k93, -1000000000), (k94, -312500000), (k0, -250000000), (k32, -1000000000)], 0⟩
private def row1598 : Row := ⟨[(k93, 1000000000), (k94, 687500000), (k17, -1000000000)], 0⟩
private def row1600 : Row := ⟨[(k93, 1000000000), (k94, 729166666), (k18, -1000000000)], 2⟩
private def row1602 : Row := ⟨[(k93, 1000000000), (k94, 770833333), (k19, -1000000000)], 2⟩
private def row1604 : Row := ⟨[(k93, 1000000000), (k94, 812500000), (k20, -1000000000)], 0⟩
private def row1606 : Row := ⟨[(k93, 1000000000), (k94, 854166666), (k21, -1000000000)], 2⟩
private def row1608 : Row := ⟨[(k93, 1000000000), (k94, 895833333), (k22, -1000000000)], 2⟩
private def row1610 : Row := ⟨[(k93, 1000000000), (k94, 937500000), (k23, -1000000000)], 0⟩
private def row1612 : Row := ⟨[(k93, 1000000000), (k94, 979166666), (k24, -1000000000)], 2⟩
private def row1694 : Row := ⟨[(k0, -210181905), (k51, -971733218), (k37, -1000000000), (k52, -238448687)], -197357860⟩
private def row1716 : Row := ⟨[(k0, -72874494), (k53, -1072874494), (k35, -1000000000)], -170040481⟩
private def row1717 : Row := ⟨[(k0, -130824408), (k53, -1036032165), (k36, -1000000000), (k54, -94792243)], -202601898⟩
private def row1740 : Row := ⟨[(k0, -156158166), (k55, -1087033046), (k35, -1000000000), (k56, -69125120)], -231309847⟩
private def row1763 : Row := ⟨[(k0, -192468494), (k57, -1153581305), (k34, -1000000000), (k58, -38887190)], -249137619⟩
private def row1767 : Row := ⟨[(k0, -631288424), (k57, -430819067), (k38, -1000000000), (k58, -1200469358)], -437713412⟩
private def row1786 : Row := ⟨[(k0, -270149588), (k59, -1232379064), (k33, -1000000000), (k60, -37770524)], -272478670⟩
private def row1839 : Row := ⟨[(k0, -419536693), (k63, -75133639), (k38, -1000000000), (k64, -1344403054)], -419535722⟩
private def row2004 : Row := ⟨[(k0, -419536693), (k77, -1344403054), (k11, -1000000000), (k78, -75133639)], -419535722⟩
private def row2057 : Row := ⟨[(k0, -270149588), (k81, -37770524), (k16, -1000000000), (k82, -1232379064)], -272478670⟩
private def row2080 : Row := ⟨[(k0, -192468494), (k83, -38887190), (k15, -1000000000), (k84, -1153581305)], -249137619⟩
private def row2103 : Row := ⟨[(k0, -156158166), (k85, -69125120), (k14, -1000000000), (k86, -1087033046)], -231309847⟩
private def row2126 : Row := ⟨[(k0, -130824408), (k87, -94792243), (k13, -1000000000), (k88, -1036032165)], -202601898⟩
private def row2149 : Row := ⟨[(k0, -210181905), (k89, -238448687), (k12, -1000000000), (k90, -971733218)], -197357860⟩
private def row2173 : Row := ⟨[(k0, -6600244), (k91, -1764617), (k12, -1000000000), (k92, -1004835628)], -52672141⟩

def weights : Dual := [(8337068, row17), (100000000, row20), (2178005, row122), (1748023, row126), (4514044, row174), (2766021, row176), (4514044, row270), (2336039, row272), (240821, row817), (738648, row963), (4514044, row965), (4273223, row967), (583636, row1061), (3775397, row1063), (1172514, row1111), (4867, row1118), (2757408, row1161), (6259731, row1201), (1479472, row1202), (973950, row1203), (435193, row1243), (141619, row1268), (2767707, row1279), (599253, row1280), (19667528, row1318), (291385, row1357), (296631, row1362), (624978, row1398), (470275, row1409), (1487973, row1427), (3844907, row1440), (103925, row1445), (113361, row1452), (1794653, row1489), (4514044, row1567), (4514044, row1569), (4514044, row1571), (4514044, row1573), (4514044, row1575), (4514044, row1577), (4514044, row1579), (4514044, row1581), (4514044, row1598), (4514044, row1600), (4514044, row1602), (4514044, row1604), (4514044, row1606), (4514044, row1608), (4514044, row1610), (4514044, row1612), (4514044, row1694), (2921032, row1716), (4514044, row1717), (1593012, row1740), (4514044, row1763), (2618252, row1767), (4514044, row1786), (1895792, row1839), (4514044, row2004), (4514044, row2057), (4514044, row2080), (4514044, row2103), (4514044, row2126), (1756151, row2149), (2757894, row2173)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -150443735208145351488 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case60

namespace AmbidextrousSofa.Terminals.Case61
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-28122) (-10025) .zero .zero) .zero))))))

private def row19 : Row := ⟨[(k0, 253924000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 238245656⟩
private def row80 : Row := ⟨[(k49, 1005012531), (k6, -1000000000)], 22974104⟩
private def row270 : Row := ⟨[(k57, 1177777777), (k1, -1000000000)], 12962965⟩
private def row272 : Row := ⟨[(k57, 1177777777), (k2, -1000000000)], 38888891⟩
private def row322 : Row := ⟨[(k59, 1261420171), (k2, -1000000000)], 48055181⟩
private def row470 : Row := ⟨[(k65, 1420168067), (k1, -1000000000)], 21008406⟩
private def row511 : Row := ⟨[(k66, 1408333333), (k21, -1000000000)], 144618058⟩
private def row567 : Row := ⟨[(k68, 1327272727), (k24, -1000000000)], 18181821⟩
private def row570 : Row := ⟨[(k69, 1640588235), (k1, -1000000000)], 27095591⟩
private def row611 : Row := ⟨[(k70, 1261420171), (k21, -1000000000)], 112128753⟩
private def row965 : Row := ⟨[(k84, 1177777777), (k47, -1000000000)], 38888891⟩
private def row967 : Row := ⟨[(k84, 1177777777), (k48, -1000000000)], 12962965⟩
private def row1053 : Row := ⟨[(k88, 1072874493), (k41, -1000000000)], 121457492⟩
private def row1065 : Row := ⟨[(k88, 1072874493), (k47, -1000000000)], 24291500⟩
private def row1101 : Row := ⟨[(k90, 1038787878), (k40, -1000000000)], 99595962⟩
private def row1103 : Row := ⟨[(k90, 1038787878), (k41, -1000000000)], 87878790⟩
private def row1154 : Row := ⟨[(k61, 22214158), (k65, 168913929), (k63, -191077159)], 6⟩
private def row1155 : Row := ⟨[(k63, 193547210), (k67, 25453723), (k65, -218942578)], 6⟩
private def row1191 : Row := ⟨[(k62, 466218487), (k58, 292928921), (k60, -756818978)], 6⟩
private def row1229 : Row := ⟨[(k83, 1153854166), (k87, 983234126), (k85, -2127921627)], 6⟩
private def row1278 : Row := ⟨[(k49, 1005012531), (k83, 1892857142), (k0, -1000000000)], 4⟩
private def row1310 : Row := ⟨[(k53, 1072874493), (k75, 1408333333), (k0, -1000000000)], 4⟩
private def row1316 : Row := ⟨[(k53, 1072874493), (k81, 1640588235), (k0, -1000000000)], 4⟩
private def row1325 : Row := ⟨[(k54, 2760416666), (k90, 1038787878), (k0, -1000000000)], 4⟩
private def row1357 : Row := ⟨[(k58, 1892857142), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1370 : Row := ⟨[(k59, 1261420171), (k75, 1408333333), (k0, -1000000000)], 4⟩
private def row1380 : Row := ⟨[(k59, 1261420171), (k85, 2203333333), (k0, -1000000000)], 4⟩
private def row1381 : Row := ⟨[(k60, 1640588235), (k86, 1122241086), (k0, -1000000000)], 4⟩
private def row1384 : Row := ⟨[(k59, 1261420171), (k89, 3693965517), (k0, -1000000000)], 4⟩
private def row1391 : Row := ⟨[(k62, 1520833333), (k76, 1420168067), (k0, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -312500000), (k0, -250000000), (k32, -1000000000)], 0⟩
private def row1503 : Row := ⟨[(k91, -1000000000), (k92, -354166667), (k0, -250000000), (k33, -1000000000)], 2⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 604166666), (k15, -1000000000)], 2⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 645833333), (k16, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 687500000), (k17, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1528 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1538 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1540 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1542 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1548 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1550 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -38787879), (k42, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -38787879), (k43, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -38787879), (k44, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -38787879), (k45, -1000000000)], 4⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -38787879), (k46, -1000000000)], 4⟩
private def row1637 : Row := ⟨[(k0, -5012532), (k49, -1005012532), (k38, -1000000000)], -56390973⟩
private def row1684 : Row := ⟨[(k0, -95248393), (k53, -1058650029), (k37, -1000000000), (k54, -36598365)], -209356538⟩
private def row1730 : Row := ⟨[(k0, -190727621), (k57, -1156448625), (k35, -1000000000), (k58, -34278997)], -275555701⟩
private def row1753 : Row := ⟨[(k0, -275569360), (k59, -1214348512), (k34, -1000000000), (k60, -61220849)], -306590076⟩
private def row1781 : Row := ⟨[(k0, -510427796), (k61, -71352262), (k38, -1000000000), (k62, -1439075534)], -478938381⟩
private def row1824 : Row := ⟨[(k0, -418726382), (k65, -1247165816), (k33, -1000000000), (k66, -171560566)], -346292365⟩
private def row1825 : Row := ⟨[(k0, -416400483), (k65, -968057900), (k34, -1000000000), (k66, -448342584)], -370803871⟩
private def row1851 : Row := ⟨[(k0, -357337035), (k67, -236219557), (k36, -1000000000), (k68, -1121117479)], -413429013⟩
private def row1875 : Row := ⟨[(k0, -276987207), (k69, -67355602), (k36, -1000000000), (k70, -1209631605)], -392477821⟩
private def row1950 : Row := ⟨[(k0, -416400483), (k75, -448342584), (k15, -1000000000), (k76, -968057900)], -370803871⟩
private def row2017 : Row := ⟨[(k0, -634912526), (k81, -1616030519), (k10, -1000000000), (k82, -18882008)], -507466918⟩
private def row2044 : Row := ⟨[(k0, -315851235), (k83, -365488563), (k13, -1000000000), (k84, -950362672)], -333690338⟩
private def row2045 : Row := ⟨[(k0, -190727621), (k83, -34278997), (k14, -1000000000), (k84, -1156448625)], -275555701⟩
private def row2068 : Row := ⟨[(k0, -143720167), (k85, -43775702), (k13, -1000000000), (k86, -1099944465)], -250284213⟩
private def row2091 : Row := ⟨[(k0, -95248393), (k87, -36598365), (k12, -1000000000), (k88, -1058650029)], -209356538⟩
private def row2092 : Row := ⟨[(k0, -72874494), (k88, -1072874494), (k13, -1000000000)], -186234813⟩
private def row2114 : Row := ⟨[(k0, -134644649), (k89, -133358913), (k11, -1000000000), (k90, -1001285737)], -188775846⟩

def weights : Dual := [(100000000, row19), (3305893, row80), (2692046, row270), (1399163, row272), (2767503, row322), (1310921, row470), (343131, row511), (151562, row567), (163699, row570), (3823536, row611), (1406958, row965), (4166667, row967), (3511560, row1053), (2759708, row1065), (3305893, row1101), (655107, row1103), (1686719, row1154), (1665193, row1155), (84564, row1191), (155093, row1229), (335646, row1278), (7127, row1310), (4104296, row1316), (55243, row1325), (62370, row1357), (212831, row1370), (153156, row1380), (166304, row1381), (150424, row1384), (470974, row1391), (4166667, row1487), (4166667, row1489), (4166667, row1491), (4166667, row1493), (4166667, row1495), (4166667, row1497), (4166667, row1499), (4166667, row1501), (3324172, row1503), (3475735, row1514), (4166667, row1516), (4166667, row1518), (4166667, row1520), (4166667, row1522), (4166667, row1524), (4166667, row1528), (4166667, row1530), (4015104, row1532), (4166667, row1538), (4166667, row1540), (4166667, row1542), (4166667, row1548), (4166667, row1550), (4166667, row1569), (4166667, row1571), (4166667, row1573), (4166667, row1575), (4166667, row1577), (3641539, row1637), (4166667, row1684), (4166667, row1730), (3411208, row1753), (525128, row1781), (842494, row1824), (755458, row1825), (179432, row1851), (3987235, row1875), (690932, row1950), (4166667, row2017), (1837147, row2044), (4166667, row2045), (169675, row2068), (4166667, row2091), (2159844, row2092), (4166667, row2114)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -217038216202148631937 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case61
