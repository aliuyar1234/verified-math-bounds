import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.Terminals.Case62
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-38867) (-28121) .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1415 : Row := ⟨[(k89, -1000000000), (k90, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1417 : Row := ⟨[(k89, -1000000000), (k90, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1419 : Row := ⟨[(k89, -1000000000), (k90, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1421 : Row := ⟨[(k89, -1000000000), (k90, -312500000), (k0, -250000000), (k32, -1000000000)], 0⟩
private def row1423 : Row := ⟨[(k89, -1000000000), (k90, -354166667), (k0, -250000000), (k33, -1000000000)], 2⟩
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
private def row1480 : Row := ⟨[(k91, 1000000000), (k92, 562500000), (k14, -1000000000)], 0⟩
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

def weights : Dual := [(100000000, row16), (58294690, row18), (6595612, row44), (13191224, row1407), (6595612, row1409), (6595612, row1411), (6595612, row1413), (6595612, row1415), (6595612, row1417), (6595612, row1419), (6595612, row1421), (6595612, row1423), (6595612, row1434), (6595612, row1436), (6595612, row1438), (6595612, row1440), (6595612, row1442), (6595612, row1444), (6595612, row1446), (6595612, row1448), (6595612, row1450), (6595612, row1452), (13191224, row1454), (6595612, row1456), (6595612, row1458), (6595612, row1460), (6595612, row1462), (6595612, row1464), (6595612, row1466), (6595612, row1468), (6595612, row1470), (6595612, row1480), (6595612, row1481), (6595612, row1483), (6595612, row1485), (6595612, row1487), (6595612, row1489), (6595612, row1491), (6595612, row1493), (6595612, row1495), (6595612, row1497), (6595612, row1499), (6595612, row1501)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -513502431594634013888 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case62

namespace AmbidextrousSofa.Terminals.Case63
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-47931) (-38866) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row21 : Row := ⟨[(k0, 319920000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 263984096⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1335 : Row := ⟨[(k87, -1000000000), (k88, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1337 : Row := ⟨[(k87, -1000000000), (k88, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1339 : Row := ⟨[(k87, -1000000000), (k88, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1341 : Row := ⟨[(k87, -1000000000), (k88, -312500000), (k0, -250000000), (k32, -1000000000)], 0⟩
private def row1343 : Row := ⟨[(k87, -1000000000), (k88, -354166667), (k0, -250000000), (k33, -1000000000)], 2⟩
private def row1345 : Row := ⟨[(k87, -1000000000), (k88, -395833334), (k0, -250000000), (k34, -1000000000)], 2⟩
private def row1352 : Row := ⟨[(k87, 1000000000), (k88, 562500000), (k14, -1000000000)], 0⟩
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

def weights : Dual := [(100000000, row17), (11591437, row21), (4649643, row44), (9299286, row1327), (4649643, row1329), (4649643, row1331), (4649643, row1333), (4649643, row1335), (4649643, row1337), (4649643, row1339), (4649643, row1341), (4649643, row1343), (4649643, row1345), (4649643, row1352), (4649643, row1354), (4649643, row1356), (4649643, row1358), (4649643, row1360), (4649643, row1362), (4649643, row1364), (4649643, row1366), (4649643, row1368), (4649643, row1370), (4649643, row1372), (9299286, row1374), (4649643, row1376), (4649643, row1378), (4649643, row1380), (4649643, row1382), (4649643, row1384), (4649643, row1386), (4649643, row1388), (4649643, row1390), (4649643, row1403), (4649643, row1405), (4649643, row1407), (4649643, row1409), (4649643, row1411), (4649643, row1413), (4649643, row1415), (4649643, row1417), (4649643, row1419), (4649643, row1421)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -632040765151973206424 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case63

namespace AmbidextrousSofa.Terminals.Case64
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-56548) (-47930) .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1247 : Row := ⟨[(k85, -1000000000), (k86, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -312500000), (k0, -250000000), (k32, -1000000000)], 0⟩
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
private def row1308 : Row := ⟨[(k87, 1000000000), (k88, 312500000), (k8, -1000000000)], 0⟩
private def row1325 : Row := ⟨[(k87, -1000000000), (k88, -645833334), (k0, -148809524), (k40, -1000000000)], 4⟩
private def row1327 : Row := ⟨[(k87, -1000000000), (k88, -687500000), (k0, -148809524), (k41, -1000000000)], 2⟩
private def row1329 : Row := ⟨[(k87, -1000000000), (k88, -729166667), (k0, -148809524), (k42, -1000000000)], 4⟩
private def row1331 : Row := ⟨[(k87, -1000000000), (k88, -770833334), (k0, -148809524), (k43, -1000000000)], 4⟩
private def row1333 : Row := ⟨[(k87, -1000000000), (k88, -812500000), (k0, -148809524), (k44, -1000000000)], 2⟩
private def row1335 : Row := ⟨[(k87, -1000000000), (k88, -854166667), (k0, -148809524), (k45, -1000000000)], 4⟩
private def row1337 : Row := ⟨[(k87, -1000000000), (k88, -895833334), (k0, -148809524), (k46, -1000000000)], 4⟩
private def row1339 : Row := ⟨[(k87, -1000000000), (k88, -937500000), (k0, -148809524), (k47, -1000000000)], 2⟩
private def row1341 : Row := ⟨[(k87, -1000000000), (k88, -979166667), (k0, -148809524), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row17), (4166667, row44), (8333333, row1247), (4166667, row1249), (4166667, row1251), (4166667, row1253), (4166667, row1255), (4166667, row1257), (4166667, row1259), (2849773, row1261), (2849773, row1276), (4166667, row1278), (4166667, row1280), (4166667, row1282), (4166667, row1284), (4166667, row1286), (4166667, row1288), (4166667, row1290), (4166667, row1292), (8333333, row1294), (4166667, row1296), (4166667, row1298), (4166667, row1300), (4166667, row1302), (4166667, row1304), (4166667, row1306), (4166667, row1308), (4166667, row1325), (4166667, row1327), (4166667, row1329), (4166667, row1331), (4166667, row1333), (4166667, row1335), (4166667, row1337), (4166667, row1339), (4166667, row1341)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -659616859433099005874 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case64

namespace AmbidextrousSofa.Terminals.Case65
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-65935) (-56547) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1179 : Row := ⟨[(k83, -1000000000), (k84, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
private def row1183 : Row := ⟨[(k83, -1000000000), (k84, -354166667), (k0, -250000000), (k33, -1000000000)], 2⟩
private def row1185 : Row := ⟨[(k83, -1000000000), (k84, -395833334), (k0, -250000000), (k34, -1000000000)], 2⟩
private def row1194 : Row := ⟨[(k83, 1000000000), (k84, 604166666), (k15, -1000000000)], 2⟩
private def row1196 : Row := ⟨[(k83, 1000000000), (k84, 645833333), (k16, -1000000000)], 2⟩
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
private def row1228 : Row := ⟨[(k85, 1000000000), (k86, 312500000), (k8, -1000000000)], 0⟩
private def row1249 : Row := ⟨[(k85, -1000000000), (k86, -729166667), (k0, -197802198), (k42, -1000000000)], 4⟩
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -770833334), (k0, -197802198), (k43, -1000000000)], 4⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -812500000), (k0, -197802198), (k44, -1000000000)], 2⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -854166667), (k0, -197802198), (k45, -1000000000)], 4⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -895833334), (k0, -197802198), (k46, -1000000000)], 4⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -937500000), (k0, -197802198), (k47, -1000000000)], 2⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -979166667), (k0, -197802198), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row17), (89639731, row18), (7901655, row44), (15803311, row1167), (7901655, row1169), (7901655, row1171), (7901655, row1173), (7901655, row1175), (7901655, row1177), (7901655, row1179), (7901655, row1183), (7901655, row1185), (7901655, row1194), (7901655, row1196), (7901655, row1198), (7901655, row1200), (7901655, row1202), (7901655, row1204), (7901655, row1206), (7901655, row1208), (7901655, row1210), (7901655, row1212), (15803311, row1214), (7901655, row1216), (7901655, row1218), (7901655, row1220), (7901655, row1222), (7901655, row1228), (7901655, row1249), (7901655, row1251), (7901655, row1253), (7901655, row1255), (7901655, row1257), (7901655, row1259), (7901655, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -1317999001389583861873 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case65

namespace AmbidextrousSofa.Terminals.Case66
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-75000) (-65934) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
private def row1179 : Row := ⟨[(k83, -1000000000), (k84, -270833334), (k0, -250000000), (k31, -1000000000)], 2⟩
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

def weights : Dual := [(53526686, row16), (100000000, row18), (6396945, row44), (12793890, row1167), (6396945, row1169), (6396945, row1171), (6396945, row1173), (6396945, row1175), (6396945, row1177), (6396945, row1179), (6396945, row1198), (6396945, row1200), (6396945, row1202), (6396945, row1204), (6396945, row1206), (6396945, row1208), (6396945, row1210), (6396945, row1212), (12793890, row1214), (6396945, row1216), (6396945, row1218), (6396945, row1220), (6396945, row1222), (6396945, row1224), (6396945, row1249), (6396945, row1251), (6396945, row1253), (6396945, row1255), (6396945, row1257), (6396945, row1259), (6396945, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -1228684701694227171160 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case66

namespace AmbidextrousSofa.Terminals.Case67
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 65934 75000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-76889) (-75000) .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1167 : Row := ⟨[(k83, -1000000000), (k84, -20833334), (k0, -250000000), (k25, -1000000000)], 2⟩
private def row1169 : Row := ⟨[(k83, -1000000000), (k84, -62500000), (k0, -250000000), (k26, -1000000000)], 0⟩
private def row1171 : Row := ⟨[(k83, -1000000000), (k84, -104166667), (k0, -250000000), (k27, -1000000000)], 2⟩
private def row1173 : Row := ⟨[(k83, -1000000000), (k84, -145833334), (k0, -250000000), (k28, -1000000000)], 2⟩
private def row1175 : Row := ⟨[(k83, -1000000000), (k84, -187500000), (k0, -250000000), (k29, -1000000000)], 0⟩
private def row1177 : Row := ⟨[(k83, -1000000000), (k84, -229166667), (k0, -250000000), (k30, -1000000000)], 2⟩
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
private def row1251 : Row := ⟨[(k85, -1000000000), (k86, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1253 : Row := ⟨[(k85, -1000000000), (k86, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1255 : Row := ⟨[(k85, -1000000000), (k86, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1257 : Row := ⟨[(k85, -1000000000), (k86, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1259 : Row := ⟨[(k85, -1000000000), (k86, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1261 : Row := ⟨[(k85, -1000000000), (k86, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(70660557, row15), (100000000, row18), (7110856, row44), (14221713, row1167), (7110856, row1169), (7110856, row1171), (7110856, row1173), (7110856, row1175), (7110856, row1177), (7110856, row1200), (7110856, row1202), (7110856, row1204), (7110856, row1206), (7110856, row1208), (7110856, row1210), (7110856, row1212), (14221713, row1214), (7110856, row1216), (7110856, row1218), (7110856, row1220), (7110856, row1222), (7110856, row1251), (7110856, row1253), (7110856, row1255), (7110856, row1257), (7110856, row1259), (7110856, row1261)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -1346520423776231214356 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case67

namespace AmbidextrousSofa.Terminals.Case70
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 75000 76889 .zero .zero) .zero))))))

private def row20 : Row := ⟨[(k0, 286922000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 250949886⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row170 : Row := ⟨[(k53, 1072874493), (k1, -1000000000)], 8097168⟩
private def row272 : Row := ⟨[(k57, 1177777777), (k2, -1000000000)], 38888891⟩
private def row338 : Row := ⟨[(k59, 1261420171), (k10, -1000000000)], 304349467⟩
private def row417 : Row := ⟨[(k62, 1520833333), (k24, -1000000000)], 23871530⟩
private def row470 : Row := ⟨[(k65, 1420168067), (k1, -1000000000)], 21008406⟩
private def row605 : Row := ⟨[(k70, 1261420171), (k18, -1000000000)], 208239110⟩
private def row767 : Row := ⟨[(k76, 1420168067), (k48, -1000000000)], 21008406⟩
private def row917 : Row := ⟨[(k82, 1261420171), (k48, -1000000000)], 16018395⟩
private def row965 : Row := ⟨[(k84, 1177777777), (k47, -1000000000)], 38888891⟩
private def row1061 : Row := ⟨[(k88, 1072874493), (k45, -1000000000)], 56680164⟩
private def row1063 : Row := ⟨[(k88, 1072874493), (k46, -1000000000)], 40485832⟩
private def row1065 : Row := ⟨[(k88, 1072874493), (k47, -1000000000)], 24291500⟩
private def row1111 : Row := ⟨[(k90, 1038787878), (k45, -1000000000)], 41010104⟩
private def row1242 : Row := ⟨[(k60, 584361904), (k56, 675442016), (k58, -1254481793)], 6⟩
private def row1261 : Row := ⟨[(k83, 1177777777), (k81, -1261420172)], 4⟩
private def row1265 : Row := ⟨[(k83, 1892857142), (k85, -2203333334)], 4⟩
private def row1283 : Row := ⟨[(k85, 2166136254), (k89, 2251779813), (k87, -4396518798)], 6⟩
private def row1332 : Row := ⟨[(k49, 1005012531), (k79, 1520833333), (k0, -1000000000)], 4⟩
private def row1374 : Row := ⟨[(k53, 1072874493), (k77, 1420168067), (k0, -1000000000)], 4⟩
private def row1377 : Row := ⟨[(k54, 2760416666), (k80, 1327272727), (k0, -1000000000)], 4⟩
private def row1400 : Row := ⟨[(k55, 1122241086), (k81, 1640588235), (k0, -1000000000)], 4⟩
private def row1406 : Row := ⟨[(k55, 1122241086), (k87, 2760416666), (k0, -1000000000)], 4⟩
private def row1421 : Row := ⟨[(k58, 1892857142), (k80, 1327272727), (k0, -1000000000)], 4⟩
private def row1460 : Row := ⟨[(k61, 1327272727), (k75, 1408333333), (k0, -1000000000)], 4⟩
private def row1511 : Row := ⟨[(k66, 1408333333), (k82, 1261420171), (k0, -1000000000)], 4⟩
private def row1554 : Row := ⟨[(k69, 1640588235), (k81, 1640588235), (k0, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -20833334), (k0, -261420172), (k25, -1000000000)], 4⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -62500000), (k0, -261420172), (k26, -1000000000)], 2⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -104166667), (k0, -261420172), (k27, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -145833334), (k0, -261420172), (k28, -1000000000)], 4⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -187500000), (k0, -261420172), (k29, -1000000000)], 2⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -229166667), (k0, -261420172), (k30, -1000000000)], 4⟩
private def row1579 : Row := ⟨[(k93, -1000000000), (k94, -270833334), (k0, -261420172), (k31, -1000000000)], 4⟩
private def row1581 : Row := ⟨[(k93, -1000000000), (k94, -312500000), (k0, -261420172), (k32, -1000000000)], 2⟩
private def row1596 : Row := ⟨[(k93, 1000000000), (k94, 645833333), (k16, -1000000000)], 2⟩
private def row1598 : Row := ⟨[(k93, 1000000000), (k94, 687500000), (k17, -1000000000)], 0⟩
private def row1600 : Row := ⟨[(k93, 1000000000), (k94, 729166666), (k18, -1000000000)], 2⟩
private def row1602 : Row := ⟨[(k93, 1000000000), (k94, 770833333), (k19, -1000000000)], 2⟩
private def row1604 : Row := ⟨[(k93, 1000000000), (k94, 812500000), (k20, -1000000000)], 0⟩
private def row1606 : Row := ⟨[(k93, 1000000000), (k94, 854166666), (k21, -1000000000)], 2⟩
private def row1608 : Row := ⟨[(k93, 1000000000), (k94, 895833333), (k22, -1000000000)], 2⟩
private def row1610 : Row := ⟨[(k93, 1000000000), (k94, 937500000), (k23, -1000000000)], 0⟩
private def row1612 : Row := ⟨[(k93, 1000000000), (k94, 979166666), (k24, -1000000000)], 2⟩
private def row1671 : Row := ⟨[(k0, -5012532), (k49, -1005012532), (k38, -1000000000)], -56390973⟩
private def row1717 : Row := ⟨[(k0, -72874494), (k53, -1072874494), (k36, -1000000000)], -186234813⟩
private def row1718 : Row := ⟨[(k0, -119132016), (k53, -1043465739), (k37, -1000000000), (k54, -75666277)], -219100734⟩
private def row1741 : Row := ⟨[(k0, -167659387), (k55, -1075094063), (k36, -1000000000), (k56, -92565325)], -260603106⟩
private def row1763 : Row := ⟨[(k0, -177777778), (k57, -1177777778), (k34, -1000000000)], -246296292⟩
private def row1764 : Row := ⟨[(k0, -212990632), (k57, -1119780137), (k35, -1000000000), (k58, -93210495)], -285256227⟩
private def row1787 : Row := ⟨[(k0, -294487568), (k59, -1151411224), (k34, -1000000000), (k60, -143076345)], -316812295⟩
private def row1810 : Row := ⟨[(k0, -335705557), (k61, -1269447610), (k33, -1000000000), (k62, -66257948)], -312328827⟩
private def row1858 : Row := ⟨[(k0, -417653135), (k65, -1118376173), (k33, -1000000000), (k66, -299276963)], -356461101⟩
private def row1861 : Row := ⟨[(k0, -409526059), (k65, -143127039), (k36, -1000000000), (k66, -1266399021)], -480148670⟩
private def row1908 : Row := ⟨[(k0, -283297667), (k69, -94659768), (k35, -1000000000), (k70, -1188637900)], -419711121⟩
private def row1983 : Row := ⟨[(k0, -412231620), (k75, -944437268), (k14, -1000000000), (k76, -467794353)], -439025047⟩
private def row2003 : Row := ⟨[(k0, -420168068), (k77, -1420168068), (k10, -1000000000)], -399159659⟩
private def row2033 : Row := ⟨[(k0, -335705557), (k79, -66257948), (k16, -1000000000), (k80, -1269447610)], -312328827⟩
private def row2056 : Row := ⟨[(k0, -294487568), (k81, -143076345), (k15, -1000000000), (k82, -1151411224)], -316812295⟩
private def row2075 : Row := ⟨[(k0, -874975581), (k83, -1845523596), (k10, -1000000000), (k84, -29451986)], -620049581⟩
private def row2079 : Row := ⟨[(k0, -212990632), (k83, -93210495), (k14, -1000000000), (k84, -1119780137)], -285256227⟩
private def row2124 : Row := ⟨[(k0, -540608621), (k87, -765101518), (k11, -1000000000), (k88, -775507103)], -387198700⟩
private def row2125 : Row := ⟨[(k0, -119132016), (k87, -75666277), (k12, -1000000000), (k88, -1043465739)], -219100734⟩
private def row2126 : Row := ⟨[(k0, -72874494), (k88, -1072874494), (k13, -1000000000)], -186234813⟩
private def row2148 : Row := ⟨[(k0, -171961336), (k89, -185275046), (k11, -1000000000), (k90, -986686291)], -205301216⟩

def weights : Dual := [(100000000, row20), (560949, row44), (3237584, row170), (4166667, row272), (643740, row338), (101177, row417), (1490032, row470), (3227282, row605), (1091003, row767), (3075664, row917), (816801, row965), (2274272, row1061), (4166667, row1063), (3349866, row1065), (1892395, row1111), (172674, row1242), (82362, row1261), (161160, row1265), (163927, row1283), (12079, row1332), (3348230, row1374), (114213, row1377), (229092, row1400), (977961, row1406), (150966, row1421), (2221152, row1460), (727626, row1511), (197612, row1554), (4727616, row1567), (4166667, row1569), (4166667, row1571), (4166667, row1573), (4166667, row1575), (4166667, row1577), (4166667, row1579), (4166667, row1581), (3889408, row1596), (4166667, row1598), (939384, row1600), (4166667, row1602), (4166667, row1604), (4166667, row1606), (4166667, row1608), (4166667, row1610), (4065490, row1612), (12079, row1671), (2533360, row1717), (4166667, row1718), (1259986, row1741), (3461422, row1763), (741772, row1764), (705245, row1787), (2322329, row1810), (1844338, row1858), (373320, row1861), (3424894, row1908), (3312155, row1983), (3348230, row2003), (277258, row2033), (4166667, row2056), (174697, row2075), (854511, row2079), (2174344, row2124), (4166667, row2125), (4166667, row2126), (1992322, row2148)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -344708881051399168000 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case70

namespace AmbidextrousSofa.Terminals.Case71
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 75000 76889 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-28122) (-10025) .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -261420172), (k25, -1000000000)], 4⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -261420172), (k26, -1000000000)], 2⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -261420172), (k27, -1000000000)], 4⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -261420172), (k28, -1000000000)], 4⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -261420172), (k29, -1000000000)], 2⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -261420172), (k30, -1000000000)], 4⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -261420172), (k31, -1000000000)], 4⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -312500000), (k0, -261420172), (k32, -1000000000)], 2⟩
private def row1503 : Row := ⟨[(k91, -1000000000), (k92, -354166667), (k0, -261420172), (k33, -1000000000)], 4⟩
private def row1505 : Row := ⟨[(k91, -1000000000), (k92, -395833334), (k0, -261420172), (k34, -1000000000)], 4⟩
private def row1507 : Row := ⟨[(k91, -1000000000), (k92, -437500000), (k0, -261420172), (k35, -1000000000)], 2⟩
private def row1512 : Row := ⟨[(k91, 1000000000), (k92, 562500000), (k14, -1000000000)], 0⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 604166666), (k15, -1000000000)], 2⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 645833333), (k16, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 687500000), (k17, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1526 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1528 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1534 : Row := ⟨[(k93, 1000000000), (k94, 20833333), (k1, -1000000000)], 2⟩
private def row1536 : Row := ⟨[(k93, 1000000000), (k94, 62500000), (k2, -1000000000)], 0⟩
private def row1538 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1540 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1542 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1544 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1546 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1548 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1550 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1552 : Row := ⟨[(k93, 1000000000), (k94, 395833333), (k10, -1000000000)], 2⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -604166667), (k0, -38787879), (k39, -1000000000)], 4⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -38787879), (k40, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -38787879), (k41, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -38787879), (k42, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -38787879), (k43, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -38787879), (k44, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -38787879), (k45, -1000000000)], 4⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -38787879), (k46, -1000000000)], 4⟩
private def row1579 : Row := ⟨[(k93, -1000000000), (k94, -937500000), (k0, -38787879), (k47, -1000000000)], 2⟩
private def row1581 : Row := ⟨[(k93, -1000000000), (k94, -979166667), (k0, -38787879), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row15), (74124510, row16), (7255188, row1487), (7255188, row1489), (7255188, row1491), (7255188, row1493), (7255188, row1495), (7255188, row1497), (7255188, row1499), (7255188, row1501), (7255188, row1503), (7255188, row1505), (7255188, row1507), (7255188, row1512), (7255188, row1514), (7255188, row1516), (7255188, row1518), (7255188, row1520), (7255188, row1522), (7255188, row1524), (7255188, row1526), (7255188, row1528), (7255188, row1530), (7255188, row1532), (7255188, row1534), (7255188, row1536), (7255188, row1538), (7255188, row1540), (7255188, row1542), (7255188, row1544), (7255188, row1546), (7255188, row1548), (7255188, row1550), (7255188, row1552), (7255188, row1563), (7255188, row1565), (7255188, row1567), (7255188, row1569), (7255188, row1571), (7255188, row1573), (7255188, row1575), (7255188, row1577), (7255188, row1579), (7255188, row1581)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -261001933037452342000 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case71

namespace AmbidextrousSofa.Terminals.Case72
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-38867) (-28121) .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 75000 76889 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 .zero .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1407 : Row := ⟨[(k89, -1000000000), (k90, -20833334), (k0, -261420172), (k25, -1000000000)], 4⟩
private def row1409 : Row := ⟨[(k89, -1000000000), (k90, -62500000), (k0, -261420172), (k26, -1000000000)], 2⟩
private def row1411 : Row := ⟨[(k89, -1000000000), (k90, -104166667), (k0, -261420172), (k27, -1000000000)], 4⟩
private def row1413 : Row := ⟨[(k89, -1000000000), (k90, -145833334), (k0, -261420172), (k28, -1000000000)], 4⟩
private def row1415 : Row := ⟨[(k89, -1000000000), (k90, -187500000), (k0, -261420172), (k29, -1000000000)], 2⟩
private def row1417 : Row := ⟨[(k89, -1000000000), (k90, -229166667), (k0, -261420172), (k30, -1000000000)], 4⟩
private def row1419 : Row := ⟨[(k89, -1000000000), (k90, -270833334), (k0, -261420172), (k31, -1000000000)], 4⟩
private def row1421 : Row := ⟨[(k89, -1000000000), (k90, -312500000), (k0, -261420172), (k32, -1000000000)], 2⟩
private def row1423 : Row := ⟨[(k89, -1000000000), (k90, -354166667), (k0, -261420172), (k33, -1000000000)], 4⟩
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
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -645833334), (k0, -72874494), (k40, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -687500000), (k0, -72874494), (k41, -1000000000)], 2⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -729166667), (k0, -72874494), (k42, -1000000000)], 4⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -770833334), (k0, -72874494), (k43, -1000000000)], 4⟩
private def row1493 : Row := ⟨[(k91, -1000000000), (k92, -812500000), (k0, -72874494), (k44, -1000000000)], 2⟩
private def row1495 : Row := ⟨[(k91, -1000000000), (k92, -854166667), (k0, -72874494), (k45, -1000000000)], 4⟩
private def row1497 : Row := ⟨[(k91, -1000000000), (k92, -895833334), (k0, -72874494), (k46, -1000000000)], 4⟩
private def row1499 : Row := ⟨[(k91, -1000000000), (k92, -937500000), (k0, -72874494), (k47, -1000000000)], 2⟩
private def row1501 : Row := ⟨[(k91, -1000000000), (k92, -979166667), (k0, -72874494), (k48, -1000000000)], 4⟩

def weights : Dual := [(17875952, row15), (100000000, row17), (4911498, row44), (9822996, row1407), (4911498, row1409), (4911498, row1411), (4911498, row1413), (4911498, row1415), (4911498, row1417), (4911498, row1419), (4911498, row1421), (4911498, row1423), (4911498, row1434), (4911498, row1436), (4911498, row1438), (4911498, row1440), (4911498, row1442), (4911498, row1444), (4911498, row1446), (4911498, row1448), (4911498, row1450), (4911498, row1452), (9822996, row1454), (4911498, row1456), (4911498, row1458), (4911498, row1460), (4911498, row1462), (4911498, row1464), (4911498, row1466), (4911498, row1468), (4911498, row1485), (4911498, row1487), (4911498, row1489), (4911498, row1491), (4911498, row1493), (4911498, row1495), (4911498, row1497), (4911498, row1499), (4911498, row1501)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -630641810755141090462 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case72
