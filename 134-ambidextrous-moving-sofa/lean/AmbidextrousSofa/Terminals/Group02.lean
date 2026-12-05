import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.Terminals.Case27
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 28121 38867 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-76889) (-75000) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1635 : Row := ⟨[(k95, -1000000000), (k96, -20833334), (k0, -72874494), (k25, -1000000000)], 4⟩
private def row1637 : Row := ⟨[(k95, -1000000000), (k96, -62500000), (k0, -72874494), (k26, -1000000000)], 2⟩
private def row1639 : Row := ⟨[(k95, -1000000000), (k96, -104166667), (k0, -72874494), (k27, -1000000000)], 4⟩
private def row1641 : Row := ⟨[(k95, -1000000000), (k96, -145833334), (k0, -72874494), (k28, -1000000000)], 4⟩
private def row1643 : Row := ⟨[(k95, -1000000000), (k96, -187500000), (k0, -72874494), (k29, -1000000000)], 2⟩
private def row1645 : Row := ⟨[(k95, -1000000000), (k96, -229166667), (k0, -72874494), (k30, -1000000000)], 4⟩
private def row1647 : Row := ⟨[(k95, -1000000000), (k96, -270833334), (k0, -72874494), (k31, -1000000000)], 4⟩
private def row1649 : Row := ⟨[(k95, -1000000000), (k96, -312500000), (k0, -72874494), (k32, -1000000000)], 2⟩
private def row1666 : Row := ⟨[(k95, 1000000000), (k96, 687500000), (k17, -1000000000)], 0⟩
private def row1668 : Row := ⟨[(k95, 1000000000), (k96, 729166666), (k18, -1000000000)], 2⟩
private def row1670 : Row := ⟨[(k95, 1000000000), (k96, 770833333), (k19, -1000000000)], 2⟩
private def row1672 : Row := ⟨[(k95, 1000000000), (k96, 812500000), (k20, -1000000000)], 0⟩
private def row1674 : Row := ⟨[(k95, 1000000000), (k96, 854166666), (k21, -1000000000)], 2⟩
private def row1676 : Row := ⟨[(k95, 1000000000), (k96, 895833333), (k22, -1000000000)], 2⟩
private def row1678 : Row := ⟨[(k95, 1000000000), (k96, 937500000), (k23, -1000000000)], 0⟩
private def row1680 : Row := ⟨[(k95, 1000000000), (k96, 979166666), (k24, -1000000000)], 2⟩
private def row1682 : Row := ⟨[(k97, 1000000000), (k98, 20833333), (k1, -1000000000)], 2⟩
private def row1684 : Row := ⟨[(k97, 1000000000), (k98, 62500000), (k2, -1000000000)], 0⟩
private def row1686 : Row := ⟨[(k97, 1000000000), (k98, 104166666), (k3, -1000000000)], 2⟩
private def row1688 : Row := ⟨[(k97, 1000000000), (k98, 145833333), (k4, -1000000000)], 2⟩
private def row1690 : Row := ⟨[(k97, 1000000000), (k98, 187500000), (k5, -1000000000)], 0⟩
private def row1692 : Row := ⟨[(k97, 1000000000), (k98, 229166666), (k6, -1000000000)], 2⟩
private def row1694 : Row := ⟨[(k97, 1000000000), (k98, 270833333), (k7, -1000000000)], 2⟩
private def row1696 : Row := ⟨[(k97, 1000000000), (k98, 312500000), (k8, -1000000000)], 0⟩
private def row1698 : Row := ⟨[(k97, 1000000000), (k98, 354166666), (k9, -1000000000)], 2⟩
private def row1700 : Row := ⟨[(k97, 1000000000), (k98, 395833333), (k10, -1000000000)], 2⟩
private def row1711 : Row := ⟨[(k97, -1000000000), (k98, -604166667), (k0, -261420172), (k39, -1000000000)], 4⟩
private def row1713 : Row := ⟨[(k97, -1000000000), (k98, -645833334), (k0, -261420172), (k40, -1000000000)], 4⟩
private def row1715 : Row := ⟨[(k97, -1000000000), (k98, -687500000), (k0, -261420172), (k41, -1000000000)], 2⟩
private def row1717 : Row := ⟨[(k97, -1000000000), (k98, -729166667), (k0, -261420172), (k42, -1000000000)], 4⟩
private def row1719 : Row := ⟨[(k97, -1000000000), (k98, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1721 : Row := ⟨[(k97, -1000000000), (k98, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1723 : Row := ⟨[(k97, -1000000000), (k98, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1725 : Row := ⟨[(k97, -1000000000), (k98, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1727 : Row := ⟨[(k97, -1000000000), (k98, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1729 : Row := ⟨[(k97, -1000000000), (k98, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row15), (51970445, row16), (6332102, row1635), (6332102, row1637), (6332102, row1639), (6332102, row1641), (6332102, row1643), (6332102, row1645), (6332102, row1647), (6332102, row1649), (6332102, row1666), (6332102, row1668), (6332102, row1670), (6332102, row1672), (6332102, row1674), (6332102, row1676), (6332102, row1678), (6332102, row1680), (6332102, row1682), (6332102, row1684), (6332102, row1686), (6332102, row1688), (6332102, row1690), (6332102, row1692), (6332102, row1694), (6332102, row1696), (6332102, row1698), (6332102, row1700), (6332102, row1711), (6332102, row1713), (6332102, row1715), (6332102, row1717), (6332102, row1719), (6332102, row1721), (6332102, row1723), (6332102, row1725), (6332102, row1727), (6332102, row1729)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -762299433021259654176 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case27

namespace AmbidextrousSofa.Terminals.Case30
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
private def k99 : Key := .left k49
private def k100 : Key := .right k49
private def k101 : Key := .left k50
private def k102 : Key := .right k50

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 38866 47931 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row21 : Row := ⟨[(k0, 319920000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 263984096⟩
private def row23 : Row := ⟨[(k0, 385916000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 291042456⟩
private def row224 : Row := ⟨[(k55, 1122241086), (k3, -1000000000)], 53056030⟩
private def row226 : Row := ⟨[(k55, 1122241086), (k4, -1000000000)], 74278441⟩
private def row267 : Row := ⟨[(k56, 2203333333), (k24, -1000000000)], 40902780⟩
private def row320 : Row := ⟨[(k59, 1261420171), (k1, -1000000000)], 16018395⟩
private def row324 : Row := ⟨[(k59, 1261420171), (k3, -1000000000)], 80091967⟩
private def row365 : Row := ⟨[(k60, 1640588235), (k23, -1000000000)], 81286767⟩
private def row367 : Row := ⟨[(k60, 1640588235), (k24, -1000000000)], 27095591⟩
private def row472 : Row := ⟨[(k65, 1420168067), (k2, -1000000000)], 63025213⟩
private def row515 : Row := ⟨[(k66, 1408333333), (k23, -1000000000)], 61979169⟩
private def row520 : Row := ⟨[(k67, 1520833333), (k1, -1000000000)], 23871530⟩
private def row563 : Row := ⟨[(k68, 1327272727), (k22, -1000000000)], 90909093⟩
private def row570 : Row := ⟨[(k69, 1640588235), (k1, -1000000000)], 27095591⟩
private def row824 : Row := ⟨[(k79, 1261420171), (k27, -1000000000)], 80091967⟩
private def row924 : Row := ⟨[(k83, 1408333333), (k27, -1000000000)], 103298614⟩
private def row967 : Row := ⟨[(k84, 1420168067), (k48, -1000000000)], 21008406⟩
private def row974 : Row := ⟨[(k85, 1420168067), (k27, -1000000000)], 105042019⟩
private def row1022 : Row := ⟨[(k87, 1520833333), (k26, -1000000000)], 71614586⟩
private def row1065 : Row := ⟨[(k88, 1327272727), (k47, -1000000000)], 54545457⟩
private def row1072 : Row := ⟨[(k89, 1640588235), (k26, -1000000000)], 81286767⟩
private def row1074 : Row := ⟨[(k89, 1640588235), (k27, -1000000000)], 135477944⟩
private def row1113 : Row := ⟨[(k90, 1261420171), (k46, -1000000000)], 80091967⟩
private def row1115 : Row := ⟨[(k90, 1261420171), (k47, -1000000000)], 48055181⟩
private def row1120 : Row := ⟨[(k91, 1892857142), (k25, -1000000000)], 33482145⟩
private def row1159 : Row := ⟨[(k92, 1177777777), (k44, -1000000000)], 116666669⟩
private def row1211 : Row := ⟨[(k94, 1122241086), (k45, -1000000000)], 74278441⟩
private def row1213 : Row := ⟨[(k94, 1122241086), (k46, -1000000000)], 53056030⟩
private def row1453 : Row := ⟨[(k70, 150032550), (k66, 146247550), (k68, -295694873)], 6⟩
private def row1505 : Row := ⟨[(k89, 584361904), (k93, 675442016), (k91, -1254481793)], 6⟩
private def row1536 : Row := ⟨[(k80, 1261420171), (k82, -1327272728)], 4⟩
private def row1552 : Row := ⟨[(k86, 193547210), (k82, 25453723), (k84, -218942578)], 6⟩
private def row1643 : Row := ⟨[(k56, 2203333333), (k84, 1420168067), (k0, -1000000000)], 4⟩
private def row1782 : Row := ⟨[(k65, 1420168067), (k93, 2203333333), (k0, -1000000000)], 4⟩
private def row1899 : Row := ⟨[(k101, -1000000000), (k102, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1901 : Row := ⟨[(k101, -1000000000), (k102, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1903 : Row := ⟨[(k101, -1000000000), (k102, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1905 : Row := ⟨[(k101, -1000000000), (k102, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1907 : Row := ⟨[(k101, -1000000000), (k102, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1909 : Row := ⟨[(k101, -1000000000), (k102, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1926 : Row := ⟨[(k101, 1000000000), (k102, 687500000), (k17, -1000000000)], 0⟩
private def row1928 : Row := ⟨[(k101, 1000000000), (k102, 729166666), (k18, -1000000000)], 2⟩
private def row1930 : Row := ⟨[(k101, 1000000000), (k102, 770833333), (k19, -1000000000)], 2⟩
private def row1932 : Row := ⟨[(k101, 1000000000), (k102, 812500000), (k20, -1000000000)], 0⟩
private def row1934 : Row := ⟨[(k101, 1000000000), (k102, 854166666), (k21, -1000000000)], 2⟩
private def row1936 : Row := ⟨[(k101, 1000000000), (k102, 895833333), (k22, -1000000000)], 2⟩
private def row2077 : Row := ⟨[(k0, -122241087), (k55, -1122241087), (k36, -1000000000)], -244057720⟩
private def row2078 : Row := ⟨[(k0, -319870561), (k55, -917089384), (k37, -1000000000), (k56, -402781178)], -346947550⟩
private def row2080 : Row := ⟨[(k0, -1100144411), (k55, -107116530), (k39, -1000000000), (k56, -1993027882)], -707794775⟩
private def row2124 : Row := ⟨[(k0, -291952274), (k59, -1159845667), (k35, -1000000000), (k60, -132106607)], -349148363⟩
private def row2127 : Row := ⟨[(k0, -636703622), (k59, -12923374), (k38, -1000000000), (k60, -1623780248)], -564793163⟩
private def row2195 : Row := ⟨[(k0, -418427136), (k65, -1211256208), (k34, -1000000000), (k66, -207170928)], -398281704⟩
private def row2196 : Row := ⟨[(k0, -414349831), (k65, -721979620), (k35, -1000000000), (k66, -692370211)], -438242324⟩
private def row2197 : Row := ⟨[(k0, -410262010), (k65, -231441148), (k36, -1000000000), (k66, -1178820863)], -478163079⟩
private def row2218 : Row := ⟨[(k0, -513156733), (k67, -1460517182), (k33, -1000000000), (k68, -52639551)], -402310417⟩
private def row2244 : Row := ⟨[(k0, -324180072), (k69, -271550172), (k35, -1000000000), (k70, -1052629900)], -419618536⟩
private def row2367 : Row := ⟨[(k0, -324180072), (k79, -1052629900), (k14, -1000000000), (k80, -271550172)], -419618536⟩
private def row2416 : Row := ⟨[(k0, -418427136), (k83, -207170928), (k15, -1000000000), (k84, -1211256208)], -398281704⟩
private def row2417 : Row := ⟨[(k0, -420168068), (k84, -1420168068), (k16, -1000000000)], -357142853⟩
private def row2440 : Row := ⟨[(k0, -409801854), (k85, -176222387), (k15, -1000000000), (k86, -1233579467)], -393084193⟩
private def row2464 : Row := ⟨[(k0, -329566132), (k87, -18019605), (k15, -1000000000), (k88, -1311546528)], -346429841⟩
private def row2484 : Row := ⟨[(k0, -636703622), (k89, -1623780248), (k11, -1000000000), (k90, -12923374)], -564793163⟩
private def row2487 : Row := ⟨[(k0, -291952274), (k89, -132106607), (k14, -1000000000), (k90, -1159845667)], -349148363⟩
private def row2507 : Row := ⟨[(k0, -891786288), (k91, -1890022527), (k10, -1000000000), (k92, -1763762)], -635322475⟩
private def row2533 : Row := ⟨[(k0, -319870561), (k93, -402781178), (k12, -1000000000), (k94, -917089384)], -346947550⟩
private def row2534 : Row := ⟨[(k0, -122241087), (k94, -1122241087), (k13, -1000000000)], -244057720⟩

def weights : Dual := [(100000000, row21), (26501081, row23), (3916176, row224), (5270878, row226), (2586766, row267), (107660, row320), (1354702, row324), (2656103, row365), (2684113, row367), (5270878, row472), (2614775, row515), (5061836, row520), (1166426, row563), (101382, row570), (294647, row824), (436968, row924), (5270878, row967), (77166, row974), (19888, row1022), (1658634, row1065), (5250990, row1072), (357645, row1074), (963545, row1113), (3612244, row1115), (5270878, row1120), (7893, row1159), (5270878, row1211), (4307333, row1213), (4297364, row1453), (11910, row1505), (76011, row1536), (3963558, row1552), (3144559, row1643), (959894, row1782), (4104453, row1899), (5270878, row1901), (5270878, row1903), (5270878, row1905), (5270878, row1907), (5270878, row1909), (5270878, row1926), (5270878, row1928), (5270878, row1930), (5270878, row1932), (5270878, row1934), (4104453, row1936), (4376622, row2077), (5270878, row2078), (5270878, row2080), (1531700, row2124), (5270878, row2127), (5270878, row2195), (3126670, row2196), (894256, row2197), (5270878, row2218), (612508, row2244), (353090, row2367), (2970478, row2416), (5270878, row2417), (621878, row2440), (1678522, row2464), (5270878, row2484), (4917788, row2487), (5270878, row2507), (5270878, row2533), (5270878, row2534)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -68044361801607989308 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case30

namespace AmbidextrousSofa.Terminals.Case31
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
private def k99 : Key := .left k49
private def k100 : Key := .right k49
private def k101 : Key := .left k50
private def k102 : Key := .right k50

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 38866 47931 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-28122) (-10025) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row19 : Row := ⟨[(k0, 253924000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 238245656⟩
private def row20 : Row := ⟨[(k0, 286922000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 250949886⟩
private def row224 : Row := ⟨[(k55, 1122241086), (k3, -1000000000)], 53056030⟩
private def row226 : Row := ⟨[(k55, 1122241086), (k4, -1000000000)], 74278441⟩
private def row322 : Row := ⟨[(k59, 1261420171), (k2, -1000000000)], 48055181⟩
private def row363 : Row := ⟨[(k60, 1640588235), (k22, -1000000000)], 135477944⟩
private def row367 : Row := ⟨[(k60, 1640588235), (k24, -1000000000)], 27095591⟩
private def row370 : Row := ⟨[(k61, 1327272727), (k1, -1000000000)], 18181821⟩
private def row413 : Row := ⟨[(k62, 1520833333), (k22, -1000000000)], 119357641⟩
private def row420 : Row := ⟨[(k63, 1408333333), (k1, -1000000000)], 20659725⟩
private def row422 : Row := ⟨[(k63, 1408333333), (k2, -1000000000)], 61979169⟩
private def row463 : Row := ⟨[(k64, 1420168067), (k22, -1000000000)], 105042019⟩
private def row465 : Row := ⟨[(k64, 1420168067), (k23, -1000000000)], 63025213⟩
private def row565 : Row := ⟨[(k68, 1327272727), (k23, -1000000000)], 54545457⟩
private def row872 : Row := ⟨[(k81, 1327272727), (k26, -1000000000)], 54545457⟩
private def row922 : Row := ⟨[(k83, 1408333333), (k26, -1000000000)], 61979169⟩
private def row1017 : Row := ⟨[(k86, 1408333333), (k48, -1000000000)], 20659725⟩
private def row1020 : Row := ⟨[(k87, 1520833333), (k25, -1000000000)], 23871530⟩
private def row1063 : Row := ⟨[(k88, 1327272727), (k46, -1000000000)], 90909093⟩
private def row1065 : Row := ⟨[(k88, 1327272727), (k47, -1000000000)], 54545457⟩
private def row1070 : Row := ⟨[(k89, 1640588235), (k25, -1000000000)], 27095591⟩
private def row1072 : Row := ⟨[(k89, 1640588235), (k26, -1000000000)], 81286767⟩
private def row1117 : Row := ⟨[(k90, 1261420171), (k48, -1000000000)], 16018395⟩
private def row1213 : Row := ⟨[(k94, 1122241086), (k46, -1000000000)], 53056030⟩
private def row1261 : Row := ⟨[(k96, 1072874493), (k45, -1000000000)], 56680164⟩
private def row1452 : Row := ⟨[(k89, 584361904), (k93, 675442016), (k91, -1254481793)], 6⟩
private def row1480 : Row := ⟨[(k82, 1520833333), (k80, -1640588236)], 4⟩
private def row1493 : Row := ⟨[(k88, 22214158), (k84, 168913929), (k86, -191077159)], 6⟩
private def row1575 : Row := ⟨[(k56, 2203333333), (k80, 1640588235), (k0, -1000000000)], 4⟩
private def row1658 : Row := ⟨[(k61, 1327272727), (k91, 1892857142), (k0, -1000000000)], 4⟩
private def row1686 : Row := ⟨[(k63, 1408333333), (k95, 2760416666), (k0, -1000000000)], 4⟩
private def row1728 : Row := ⟨[(k67, 1520833333), (k89, 1640588235), (k0, -1000000000)], 4⟩
private def row1813 : Row := ⟨[(k99, -1000000000), (k100, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1815 : Row := ⟨[(k99, -1000000000), (k100, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1817 : Row := ⟨[(k99, -1000000000), (k100, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1819 : Row := ⟨[(k99, -1000000000), (k100, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1821 : Row := ⟨[(k99, -1000000000), (k100, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1823 : Row := ⟨[(k99, -1000000000), (k100, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1825 : Row := ⟨[(k99, -1000000000), (k100, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1840 : Row := ⟨[(k99, 1000000000), (k100, 645833333), (k16, -1000000000)], 2⟩
private def row1842 : Row := ⟨[(k99, 1000000000), (k100, 687500000), (k17, -1000000000)], 0⟩
private def row1844 : Row := ⟨[(k99, 1000000000), (k100, 729166666), (k18, -1000000000)], 2⟩
private def row1846 : Row := ⟨[(k99, 1000000000), (k100, 770833333), (k19, -1000000000)], 2⟩
private def row1848 : Row := ⟨[(k99, 1000000000), (k100, 812500000), (k20, -1000000000)], 0⟩
private def row1850 : Row := ⟨[(k99, 1000000000), (k100, 854166666), (k21, -1000000000)], 2⟩
private def row1852 : Row := ⟨[(k99, 1000000000), (k100, 895833333), (k22, -1000000000)], 2⟩
private def row1864 : Row := ⟨[(k101, 1000000000), (k102, 145833333), (k4, -1000000000)], 2⟩
private def row1866 : Row := ⟨[(k101, 1000000000), (k102, 187500000), (k5, -1000000000)], 0⟩
private def row1868 : Row := ⟨[(k101, 1000000000), (k102, 229166666), (k6, -1000000000)], 2⟩
private def row1870 : Row := ⟨[(k101, 1000000000), (k102, 270833333), (k7, -1000000000)], 2⟩
private def row1872 : Row := ⟨[(k101, 1000000000), (k102, 312500000), (k8, -1000000000)], 0⟩
private def row1874 : Row := ⟨[(k101, 1000000000), (k102, 354166666), (k9, -1000000000)], 2⟩
private def row1889 : Row := ⟨[(k101, -1000000000), (k102, -645833334), (k0, -38787879), (k40, -1000000000)], 4⟩
private def row1891 : Row := ⟨[(k101, -1000000000), (k102, -687500000), (k0, -38787879), (k41, -1000000000)], 2⟩
private def row1893 : Row := ⟨[(k101, -1000000000), (k102, -729166667), (k0, -38787879), (k42, -1000000000)], 4⟩
private def row1895 : Row := ⟨[(k101, -1000000000), (k102, -770833334), (k0, -38787879), (k43, -1000000000)], 4⟩
private def row1897 : Row := ⟨[(k101, -1000000000), (k102, -812500000), (k0, -38787879), (k44, -1000000000)], 2⟩
private def row1899 : Row := ⟨[(k101, -1000000000), (k102, -854166667), (k0, -38787879), (k45, -1000000000)], 4⟩
private def row2039 : Row := ⟨[(k0, -130694430), (k55, -1113465991), (k36, -1000000000), (k56, -17228440)], -246704086⟩
private def row2040 : Row := ⟨[(k0, -324044113), (k55, -912756977), (k37, -1000000000), (k56, -411287136)], -328455735⟩
private def row2086 : Row := ⟨[(k0, -300418422), (k59, -1131680399), (k35, -1000000000), (k60, -168738023)], -343294079⟩
private def row2090 : Row := ⟨[(k0, -636447461), (k59, -13775573), (k39, -1000000000), (k60, -1622671889)], -510091991⟩
private def row2109 : Row := ⟨[(k0, -333743645), (k61, -1282900725), (k34, -1000000000), (k62, -50842920)], -345186547⟩
private def row2132 : Row := ⟨[(k0, -408356415), (k63, -1405586656), (k33, -1000000000), (k64, -2769760)], -351050559⟩
private def row2137 : Row := ⟨[(k0, -420149992), (k63, -2151025), (k38, -1000000000), (k64, -1417998967)], -440765457⟩
private def row2180 : Row := ⟨[(k0, -506809036), (k67, -1410642419), (k33, -1000000000), (k68, -96166617)], -393443116⟩
private def row2351 : Row := ⟨[(k0, -331099135), (k81, -1301034509), (k12, -1000000000), (k82, -30064626)], -414598385⟩
private def row2355 : Row := ⟨[(k0, -506809036), (k81, -96166617), (k16, -1000000000), (k82, -1410642419)], -393443116⟩
private def row2379 : Row := ⟨[(k0, -420108837), (k83, -7048424), (k16, -1000000000), (k84, -1413060414)], -356671242⟩
private def row2422 : Row := ⟨[(k0, -509070869), (k87, -1428413964), (k11, -1000000000), (k88, -80656905)], -480056534⟩
private def row2426 : Row := ⟨[(k0, -333743645), (k87, -50842920), (k15, -1000000000), (k88, -1282900725)], -345186547⟩
private def row2445 : Row := ⟨[(k0, -636447461), (k89, -1622671889), (k10, -1000000000), (k90, -13775573)], -510091991⟩
private def row2446 : Row := ⟨[(k0, -568632625), (k89, -1329249966), (k11, -1000000000), (k90, -239382660)], -486913734⟩
private def row2449 : Row := ⟨[(k0, -300418422), (k89, -168738023), (k14, -1000000000), (k90, -1131680399)], -343294079⟩
private def row2496 : Row := ⟨[(k0, -130694430), (k93, -17228440), (k13, -1000000000), (k94, -1113465991)], -246704086⟩
private def row2519 : Row := ⟨[(k0, -139283412), (k95, -108629158), (k12, -1000000000), (k96, -1030654255)], -224054698⟩

def weights : Dual := [(15618476, row19), (100000000, row20), (4817436, row224), (3880517, row226), (4374562, row322), (442874, row363), (4817436, row367), (4574948, row370), (161052, row413), (242488, row420), (442874, row422), (282561, row463), (4529153, row465), (288284, row565), (834562, row872), (1070, row922), (242744, row1017), (3695243, row1020), (37669, row1063), (4817436, row1065), (1122193, row1070), (1258250, row1072), (4574693, row1117), (4779768, row1213), (3880517, row1261), (122878, row1452), (936920, row1480), (1789142, row1493), (936920, row1575), (81437, row1658), (158963, row1686), (3690550, row1728), (2723554, row1813), (4817436, row1815), (4817436, row1817), (4817436, row1819), (4817436, row1821), (4817436, row1823), (4817436, row1825), (3610041, row1840), (4817436, row1842), (4817436, row1844), (4817436, row1846), (4817436, row1848), (4817436, row1850), (3930950, row1852), (936920, row1864), (4817436, row1866), (4817436, row1868), (4817436, row1870), (4817436, row1872), (4817436, row1874), (4817436, row1889), (4817436, row1891), (4817436, row1893), (4817436, row1895), (4817436, row1897), (936920, row1899), (4817436, row2039), (4817436, row2040), (4817436, row2086), (4817436, row2090), (4817436, row2109), (838603, row2132), (4817436, row2137), (3978833, row2180), (777956, row2351), (993526, row2355), (213870, row2379), (3762856, row2422), (4817436, row2426), (4817436, row2445), (1054580, row2446), (4817436, row2449), (4817436, row2496), (4039480, row2519)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -45221034158140641486 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case31

namespace AmbidextrousSofa.Terminals.Case32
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
private def k99 : Key := .left k49
private def k100 : Key := .right k49

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-38867) (-28121) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 38866 47931 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row19 : Row := ⟨[(k0, 253924000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 238245656⟩
private def row174 : Row := ⟨[(k53, 1072874493), (k3, -1000000000)], 40485832⟩
private def row224 : Row := ⟨[(k55, 1122241086), (k3, -1000000000)], 53056030⟩
private def row270 : Row := ⟨[(k57, 1177777777), (k1, -1000000000)], 12962965⟩
private def row272 : Row := ⟨[(k57, 1177777777), (k2, -1000000000)], 38888891⟩
private def row320 : Row := ⟨[(k59, 1261420171), (k1, -1000000000)], 16018395⟩
private def row365 : Row := ⟨[(k60, 1640588235), (k23, -1000000000)], 81286767⟩
private def row517 : Row := ⟨[(k66, 1408333333), (k24, -1000000000)], 20659725⟩
private def row617 : Row := ⟨[(k70, 1261420171), (k24, -1000000000)], 16018395⟩
private def row772 : Row := ⟨[(k77, 1177777777), (k26, -1000000000)], 38888891⟩
private def row820 : Row := ⟨[(k79, 1261420171), (k25, -1000000000)], 16018395⟩
private def row872 : Row := ⟨[(k81, 1327272727), (k26, -1000000000)], 54545457⟩
private def row920 : Row := ⟨[(k83, 1408333333), (k25, -1000000000)], 20659725⟩
private def row1117 : Row := ⟨[(k90, 1261420171), (k48, -1000000000)], 16018395⟩
private def row1165 : Row := ⟨[(k92, 1177777777), (k47, -1000000000)], 38888891⟩
private def row1167 : Row := ⟨[(k92, 1177777777), (k48, -1000000000)], 12962965⟩
private def row1263 : Row := ⟨[(k96, 1072874493), (k46, -1000000000)], 40485832⟩
private def row1265 : Row := ⟨[(k96, 1072874493), (k47, -1000000000)], 24291500⟩
private def row1311 : Row := ⟨[(k63, 193547210), (k67, 25453723), (k65, -218942578)], 6⟩
private def row1356 : Row := ⟨[(k64, 219777970), (k60, 225465995), (k62, -444364496)], 6⟩
private def row1357 : Row := ⟨[(k62, 466218487), (k58, 292928921), (k60, -756818978)], 6⟩
private def row1511 : Row := ⟨[(k56, 2203333333), (k80, 1640588235), (k0, -1000000000)], 4⟩
private def row1566 : Row := ⟨[(k59, 1261420171), (k91, 1892857142), (k0, -1000000000)], 4⟩
private def row1582 : Row := ⟨[(k61, 1327272727), (k85, 1420168067), (k0, -1000000000)], 4⟩
private def row1586 : Row := ⟨[(k61, 1327272727), (k89, 1640588235), (k0, -1000000000)], 4⟩
private def row1622 : Row := ⟨[(k65, 1420168067), (k81, 1327272727), (k0, -1000000000)], 4⟩
private def row1627 : Row := ⟨[(k66, 1408333333), (k86, 1408333333), (k0, -1000000000)], 4⟩
private def row1641 : Row := ⟨[(k68, 1327272727), (k78, 1892857142), (k0, -1000000000)], 4⟩
private def row1645 : Row := ⟨[(k68, 1327272727), (k82, 1520833333), (k0, -1000000000)], 4⟩
private def row1666 : Row := ⟨[(k69, 1640588235), (k81, 1327272727), (k0, -1000000000)], 4⟩
private def row1669 : Row := ⟨[(k70, 1261420171), (k84, 1420168067), (k0, -1000000000)], 4⟩
private def row1688 : Row := ⟨[(k71, 1892857142), (k81, 1327272727), (k0, -1000000000)], 4⟩
private def row1693 : Row := ⟨[(k72, 1177777777), (k86, 1408333333), (k0, -1000000000)], 4⟩
private def row1731 : Row := ⟨[(k97, -1000000000), (k98, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1733 : Row := ⟨[(k97, -1000000000), (k98, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1735 : Row := ⟨[(k97, -1000000000), (k98, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1737 : Row := ⟨[(k97, -1000000000), (k98, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1739 : Row := ⟨[(k97, -1000000000), (k98, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1741 : Row := ⟨[(k97, -1000000000), (k98, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1743 : Row := ⟨[(k97, -1000000000), (k98, -354166667), (k0, -108932462), (k33, -1000000000)], 4⟩
private def row1745 : Row := ⟨[(k97, -1000000000), (k98, -395833334), (k0, -108932462), (k34, -1000000000)], 4⟩
private def row1756 : Row := ⟨[(k97, 1000000000), (k98, 645833333), (k16, -1000000000)], 2⟩
private def row1758 : Row := ⟨[(k97, 1000000000), (k98, 687500000), (k17, -1000000000)], 0⟩
private def row1760 : Row := ⟨[(k97, 1000000000), (k98, 729166666), (k18, -1000000000)], 2⟩
private def row1762 : Row := ⟨[(k97, 1000000000), (k98, 770833333), (k19, -1000000000)], 2⟩
private def row1764 : Row := ⟨[(k97, 1000000000), (k98, 812500000), (k20, -1000000000)], 0⟩
private def row1766 : Row := ⟨[(k97, 1000000000), (k98, 854166666), (k21, -1000000000)], 2⟩
private def row1768 : Row := ⟨[(k97, 1000000000), (k98, 895833333), (k22, -1000000000)], 2⟩
private def row1770 : Row := ⟨[(k97, 1000000000), (k98, 937500000), (k23, -1000000000)], 0⟩
private def row1778 : Row := ⟨[(k99, 1000000000), (k100, 104166666), (k3, -1000000000)], 2⟩
private def row1780 : Row := ⟨[(k99, 1000000000), (k100, 145833333), (k4, -1000000000)], 2⟩
private def row1782 : Row := ⟨[(k99, 1000000000), (k100, 187500000), (k5, -1000000000)], 0⟩
private def row1784 : Row := ⟨[(k99, 1000000000), (k100, 229166666), (k6, -1000000000)], 2⟩
private def row1786 : Row := ⟨[(k99, 1000000000), (k100, 270833333), (k7, -1000000000)], 2⟩
private def row1788 : Row := ⟨[(k99, 1000000000), (k100, 312500000), (k8, -1000000000)], 0⟩
private def row1790 : Row := ⟨[(k99, 1000000000), (k100, 354166666), (k9, -1000000000)], 2⟩
private def row1805 : Row := ⟨[(k99, -1000000000), (k100, -645833334), (k0, -72874494), (k40, -1000000000)], 4⟩
private def row1807 : Row := ⟨[(k99, -1000000000), (k100, -687500000), (k0, -72874494), (k41, -1000000000)], 2⟩
private def row1809 : Row := ⟨[(k99, -1000000000), (k100, -729166667), (k0, -72874494), (k42, -1000000000)], 4⟩
private def row1811 : Row := ⟨[(k99, -1000000000), (k100, -770833334), (k0, -72874494), (k43, -1000000000)], 4⟩
private def row1813 : Row := ⟨[(k99, -1000000000), (k100, -812500000), (k0, -72874494), (k44, -1000000000)], 2⟩
private def row1815 : Row := ⟨[(k99, -1000000000), (k100, -854166667), (k0, -72874494), (k45, -1000000000)], 4⟩
private def row1817 : Row := ⟨[(k99, -1000000000), (k100, -895833334), (k0, -72874494), (k46, -1000000000)], 4⟩
private def row1930 : Row := ⟨[(k0, -72874494), (k53, -1072874494), (k37, -1000000000)], -202429145⟩
private def row1954 : Row := ⟨[(k0, -181959197), (k55, -1060249970), (k37, -1000000000), (k56, -121709227)], -274769259⟩
private def row1977 : Row := ⟨[(k0, -204994707), (k57, -1132949896), (k36, -1000000000), (k58, -72044811)], -299991748⟩
private def row1978 : Row := ⟨[(k0, -328437960), (k57, -929631597), (k37, -1000000000), (k58, -398806363)], -334279409⟩
private def row2000 : Row := ⟨[(k0, -279384264), (k59, -1201657051), (k35, -1000000000), (k60, -77727213)], -332979522⟩
private def row2023 : Row := ⟨[(k0, -330253201), (k61, -1306835196), (k34, -1000000000), (k62, -23418006)], -343259483⟩
private def row2047 : Row := ⟨[(k0, -409611494), (k63, -1256232320), (k34, -1000000000), (k64, -153379174)], -369547908⟩
private def row2052 : Row := ⟨[(k0, -419729536), (k63, -52185330), (k39, -1000000000), (k64, -1367544206)], -389202420⟩
private def row2076 : Row := ⟨[(k0, -408658969), (k65, -39076270), (k39, -1000000000), (k66, -1369582700)], -385393381⟩
private def row2099 : Row := ⟨[(k0, -339982431), (k67, -99861957), (k38, -1000000000), (k68, -1240120474)], -369357539⟩
private def row2123 : Row := ⟨[(k0, -262727344), (k69, -5655882), (k38, -1000000000), (k70, -1257071462)], -335971334⟩
private def row2146 : Row := ⟨[(k0, -179439793), (k71, -4399451), (k37, -1000000000), (k72, -1175040343)], -298144137⟩
private def row2217 : Row := ⟨[(k0, -179437249), (k77, -1175044532), (k12, -1000000000), (k78, -4392717)], -298142332⟩
private def row2241 : Row := ⟨[(k0, -307885985), (k79, -1106837234), (k12, -1000000000), (k80, -201048752)], -353486614⟩
private def row2264 : Row := ⟨[(k0, -339933275), (k81, -1240457543), (k11, -1000000000), (k82, -99475733)], -369282942⟩
private def row2287 : Row := ⟨[(k0, -408657207), (k83, -1369792388), (k10, -1000000000), (k84, -38864820)], -385360322⟩
private def row2293 : Row := ⟨[(k0, -420106315), (k83, -7348600), (k16, -1000000000), (k84, -1412757715)], -355984281⟩
private def row2311 : Row := ⟨[(k0, -419731909), (k85, -1367828977), (k10, -1000000000), (k86, -51902932)], -389159742⟩
private def row2316 : Row := ⟨[(k0, -409668620), (k85, -160234319), (k15, -1000000000), (k86, -1249434301)], -368520533⟩
private def row2363 : Row := ⟨[(k0, -281231148), (k89, -85718331), (k14, -1000000000), (k90, -1195512818)], -332629277⟩
private def row2386 : Row := ⟨[(k0, -209467171), (k91, -83883688), (k13, -1000000000), (k92, -1125583484)], -300294701⟩
private def row2433 : Row := ⟨[(k0, -72874494), (k96, -1072874494), (k12, -1000000000)], -202429145⟩

def weights : Dual := [(100000000, row19), (1126577, row174), (1397898, row224), (382056, row270), (4166667, row272), (3784610, row320), (826622, row365), (917666, row517), (3249001, row617), (571559, row772), (585219, row820), (3595108, row872), (3581447, row920), (3948964, row1117), (3764315, row1165), (217702, row1167), (2524474, row1263), (402352, row1265), (1149960, row1311), (1991642, row1356), (1957311, row1357), (81733, row1511), (184650, row1566), (939364, row1582), (217702, row1586), (283633, row1622), (2841042, row1627), (1329, row1641), (272536, row1645), (13354, row1666), (611200, row1669), (2035, row1688), (873464, row1693), (4166667, row1731), (4166667, row1733), (4166667, row1735), (4166667, row1737), (4166667, row1739), (4166667, row1741), (4166667, row1743), (2826861, row1745), (3653483, row1756), (4166667, row1758), (4166667, row1760), (4166667, row1762), (4166667, row1764), (4166667, row1766), (4166667, row1768), (3340045, row1770), (1642192, row1778), (4166667, row1780), (4166667, row1782), (4166667, row1784), (4166667, row1786), (4166667, row1788), (4166667, row1790), (4166667, row1805), (4166667, row1807), (4166667, row1809), (4166667, row1811), (4166667, row1813), (4166667, row1815), (1642192, row1817), (1126577, row1930), (1479630, row1954), (4166667, row1977), (684960, row1978), (4166667, row2000), (1175161, row2023), (164645, row2047), (301611, row2052), (3865056, row2076), (293112, row2099), (3873554, row2123), (875499, row2146), (572888, row2217), (666952, row2241), (4166667, row2264), (3679463, row2287), (513184, row2293), (487204, row2311), (4166667, row2316), (4166667, row2363), (4166667, row2386), (2926826, row2433)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -148143476311936069932 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case32

namespace AmbidextrousSofa.Terminals.Case33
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 38866 47931 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-47931) (-38866) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row14 : Row := ⟨[(k0, 88934000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 179674206⟩
private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row1643 : Row := ⟨[(k95, -1000000000), (k96, -20833334), (k0, -108932462), (k25, -1000000000)], 4⟩
private def row1645 : Row := ⟨[(k95, -1000000000), (k96, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1647 : Row := ⟨[(k95, -1000000000), (k96, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1649 : Row := ⟨[(k95, -1000000000), (k96, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1651 : Row := ⟨[(k95, -1000000000), (k96, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1653 : Row := ⟨[(k95, -1000000000), (k96, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1655 : Row := ⟨[(k95, -1000000000), (k96, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1657 : Row := ⟨[(k95, -1000000000), (k96, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1659 : Row := ⟨[(k95, -1000000000), (k96, -354166667), (k0, -108932462), (k33, -1000000000)], 4⟩
private def row1661 : Row := ⟨[(k95, -1000000000), (k96, -395833334), (k0, -108932462), (k34, -1000000000)], 4⟩
private def row1663 : Row := ⟨[(k95, -1000000000), (k96, -437500000), (k0, -108932462), (k35, -1000000000)], 2⟩
private def row1668 : Row := ⟨[(k95, 1000000000), (k96, 562500000), (k14, -1000000000)], 0⟩
private def row1670 : Row := ⟨[(k95, 1000000000), (k96, 604166666), (k15, -1000000000)], 2⟩
private def row1672 : Row := ⟨[(k95, 1000000000), (k96, 645833333), (k16, -1000000000)], 2⟩
private def row1674 : Row := ⟨[(k95, 1000000000), (k96, 687500000), (k17, -1000000000)], 0⟩
private def row1676 : Row := ⟨[(k95, 1000000000), (k96, 729166666), (k18, -1000000000)], 2⟩
private def row1678 : Row := ⟨[(k95, 1000000000), (k96, 770833333), (k19, -1000000000)], 2⟩
private def row1680 : Row := ⟨[(k95, 1000000000), (k96, 812500000), (k20, -1000000000)], 0⟩
private def row1682 : Row := ⟨[(k95, 1000000000), (k96, 854166666), (k21, -1000000000)], 2⟩
private def row1684 : Row := ⟨[(k95, 1000000000), (k96, 895833333), (k22, -1000000000)], 2⟩
private def row1686 : Row := ⟨[(k95, 1000000000), (k96, 937500000), (k23, -1000000000)], 0⟩
private def row1688 : Row := ⟨[(k95, 1000000000), (k96, 979166666), (k24, -1000000000)], 2⟩
private def row1690 : Row := ⟨[(k97, 1000000000), (k98, 20833333), (k1, -1000000000)], 2⟩
private def row1692 : Row := ⟨[(k97, 1000000000), (k98, 62500000), (k2, -1000000000)], 0⟩
private def row1694 : Row := ⟨[(k97, 1000000000), (k98, 104166666), (k3, -1000000000)], 2⟩
private def row1696 : Row := ⟨[(k97, 1000000000), (k98, 145833333), (k4, -1000000000)], 2⟩
private def row1698 : Row := ⟨[(k97, 1000000000), (k98, 187500000), (k5, -1000000000)], 0⟩
private def row1700 : Row := ⟨[(k97, 1000000000), (k98, 229166666), (k6, -1000000000)], 2⟩
private def row1702 : Row := ⟨[(k97, 1000000000), (k98, 270833333), (k7, -1000000000)], 2⟩
private def row1704 : Row := ⟨[(k97, 1000000000), (k98, 312500000), (k8, -1000000000)], 0⟩
private def row1706 : Row := ⟨[(k97, 1000000000), (k98, 354166666), (k9, -1000000000)], 2⟩
private def row1708 : Row := ⟨[(k97, 1000000000), (k98, 395833333), (k10, -1000000000)], 2⟩
private def row1710 : Row := ⟨[(k97, 1000000000), (k98, 437500000), (k11, -1000000000)], 0⟩
private def row1717 : Row := ⟨[(k97, -1000000000), (k98, -562500000), (k0, -108932462), (k38, -1000000000)], 2⟩
private def row1719 : Row := ⟨[(k97, -1000000000), (k98, -604166667), (k0, -108932462), (k39, -1000000000)], 4⟩
private def row1721 : Row := ⟨[(k97, -1000000000), (k98, -645833334), (k0, -108932462), (k40, -1000000000)], 4⟩
private def row1723 : Row := ⟨[(k97, -1000000000), (k98, -687500000), (k0, -108932462), (k41, -1000000000)], 2⟩
private def row1725 : Row := ⟨[(k97, -1000000000), (k98, -729166667), (k0, -108932462), (k42, -1000000000)], 4⟩
private def row1727 : Row := ⟨[(k97, -1000000000), (k98, -770833334), (k0, -108932462), (k43, -1000000000)], 4⟩
private def row1729 : Row := ⟨[(k97, -1000000000), (k98, -812500000), (k0, -108932462), (k44, -1000000000)], 2⟩
private def row1731 : Row := ⟨[(k97, -1000000000), (k98, -854166667), (k0, -108932462), (k45, -1000000000)], 4⟩
private def row1733 : Row := ⟨[(k97, -1000000000), (k98, -895833334), (k0, -108932462), (k46, -1000000000)], 4⟩
private def row1735 : Row := ⟨[(k97, -1000000000), (k98, -937500000), (k0, -108932462), (k47, -1000000000)], 2⟩
private def row1737 : Row := ⟨[(k97, -1000000000), (k98, -979166667), (k0, -108932462), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row14), (49466115, row15), (6227755, row1643), (6227755, row1645), (6227755, row1647), (6227755, row1649), (6227755, row1651), (6227755, row1653), (6227755, row1655), (6227755, row1657), (6227755, row1659), (6227755, row1661), (6227755, row1663), (6227755, row1668), (6227755, row1670), (6227755, row1672), (6227755, row1674), (6227755, row1676), (6227755, row1678), (6227755, row1680), (6227755, row1682), (6227755, row1684), (6227755, row1686), (6227755, row1688), (6227755, row1690), (6227755, row1692), (6227755, row1694), (6227755, row1696), (6227755, row1698), (6227755, row1700), (6227755, row1702), (6227755, row1704), (6227755, row1706), (6227755, row1708), (6227755, row1710), (6227755, row1717), (6227755, row1719), (6227755, row1721), (6227755, row1723), (6227755, row1725), (6227755, row1727), (6227755, row1729), (6227755, row1731), (6227755, row1733), (6227755, row1735), (6227755, row1737)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -144201486140367922780 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case33

namespace AmbidextrousSofa.Terminals.Case34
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-56548) (-47930) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 38866 47931 .zero .zero) .zero))))))

private def row14 : Row := ⟨[(k0, 88934000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 179674206⟩
private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row1559 : Row := ⟨[(k93, -1000000000), (k94, -20833334), (k0, -108932462), (k25, -1000000000)], 4⟩
private def row1561 : Row := ⟨[(k93, -1000000000), (k94, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1571 : Row := ⟨[(k93, -1000000000), (k94, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1573 : Row := ⟨[(k93, -1000000000), (k94, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1575 : Row := ⟨[(k93, -1000000000), (k94, -354166667), (k0, -108932462), (k33, -1000000000)], 4⟩
private def row1577 : Row := ⟨[(k93, -1000000000), (k94, -395833334), (k0, -108932462), (k34, -1000000000)], 4⟩
private def row1584 : Row := ⟨[(k93, 1000000000), (k94, 562500000), (k14, -1000000000)], 0⟩
private def row1588 : Row := ⟨[(k93, 1000000000), (k94, 645833333), (k16, -1000000000)], 2⟩
private def row1590 : Row := ⟨[(k93, 1000000000), (k94, 687500000), (k17, -1000000000)], 0⟩
private def row1592 : Row := ⟨[(k93, 1000000000), (k94, 729166666), (k18, -1000000000)], 2⟩
private def row1594 : Row := ⟨[(k93, 1000000000), (k94, 770833333), (k19, -1000000000)], 2⟩
private def row1596 : Row := ⟨[(k93, 1000000000), (k94, 812500000), (k20, -1000000000)], 0⟩
private def row1598 : Row := ⟨[(k93, 1000000000), (k94, 854166666), (k21, -1000000000)], 2⟩
private def row1600 : Row := ⟨[(k93, 1000000000), (k94, 895833333), (k22, -1000000000)], 2⟩
private def row1602 : Row := ⟨[(k93, 1000000000), (k94, 937500000), (k23, -1000000000)], 0⟩
private def row1604 : Row := ⟨[(k93, 1000000000), (k94, 979166666), (k24, -1000000000)], 2⟩
private def row1606 : Row := ⟨[(k95, 1000000000), (k96, 20833333), (k1, -1000000000)], 2⟩
private def row1608 : Row := ⟨[(k95, 1000000000), (k96, 62500000), (k2, -1000000000)], 0⟩
private def row1610 : Row := ⟨[(k95, 1000000000), (k96, 104166666), (k3, -1000000000)], 2⟩
private def row1612 : Row := ⟨[(k95, 1000000000), (k96, 145833333), (k4, -1000000000)], 2⟩
private def row1614 : Row := ⟨[(k95, 1000000000), (k96, 187500000), (k5, -1000000000)], 0⟩
private def row1616 : Row := ⟨[(k95, 1000000000), (k96, 229166666), (k6, -1000000000)], 2⟩
private def row1618 : Row := ⟨[(k95, 1000000000), (k96, 270833333), (k7, -1000000000)], 2⟩
private def row1620 : Row := ⟨[(k95, 1000000000), (k96, 312500000), (k8, -1000000000)], 0⟩
private def row1622 : Row := ⟨[(k95, 1000000000), (k96, 354166666), (k9, -1000000000)], 2⟩
private def row1624 : Row := ⟨[(k95, 1000000000), (k96, 395833333), (k10, -1000000000)], 2⟩
private def row1635 : Row := ⟨[(k95, -1000000000), (k96, -604166667), (k0, -148809524), (k39, -1000000000)], 4⟩
private def row1637 : Row := ⟨[(k95, -1000000000), (k96, -645833334), (k0, -148809524), (k40, -1000000000)], 4⟩
private def row1639 : Row := ⟨[(k95, -1000000000), (k96, -687500000), (k0, -148809524), (k41, -1000000000)], 2⟩
private def row1641 : Row := ⟨[(k95, -1000000000), (k96, -729166667), (k0, -148809524), (k42, -1000000000)], 4⟩
private def row1643 : Row := ⟨[(k95, -1000000000), (k96, -770833334), (k0, -148809524), (k43, -1000000000)], 4⟩
private def row1645 : Row := ⟨[(k95, -1000000000), (k96, -812500000), (k0, -148809524), (k44, -1000000000)], 2⟩
private def row1647 : Row := ⟨[(k95, -1000000000), (k96, -854166667), (k0, -148809524), (k45, -1000000000)], 4⟩
private def row1649 : Row := ⟨[(k95, -1000000000), (k96, -895833334), (k0, -148809524), (k46, -1000000000)], 4⟩
private def row1651 : Row := ⟨[(k95, -1000000000), (k96, -937500000), (k0, -148809524), (k47, -1000000000)], 2⟩
private def row1653 : Row := ⟨[(k95, -1000000000), (k96, -979166667), (k0, -148809524), (k48, -1000000000)], 4⟩

def weights : Dual := [(78768662, row14), (100000000, row15), (7448694, row1559), (7448694, row1561), (7448694, row1563), (7448694, row1565), (7448694, row1567), (7448694, row1569), (7448694, row1571), (7448694, row1573), (7448694, row1575), (7448694, row1577), (7448694, row1584), (7448694, row1588), (7448694, row1590), (7448694, row1592), (7448694, row1594), (7448694, row1596), (7448694, row1598), (7448694, row1600), (7448694, row1602), (7448694, row1604), (7448694, row1606), (7448694, row1608), (7448694, row1610), (7448694, row1612), (7448694, row1614), (7448694, row1616), (7448694, row1618), (7448694, row1620), (7448694, row1622), (7448694, row1624), (7448694, row1635), (7448694, row1637), (7448694, row1639), (7448694, row1641), (7448694, row1643), (7448694, row1645), (7448694, row1647), (7448694, row1649), (7448694, row1651), (7448694, row1653)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -436730616903542149440 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case34

namespace AmbidextrousSofa.Terminals.Case35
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 38866 47931 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-65935) (-56547) .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row18 : Row := ⟨[(k0, 220926000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 225871406⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1475 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -108932462), (k25, -1000000000)], 4⟩
private def row1477 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1479 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1481 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1489 : Row := ⟨[(k91, -1000000000), (k92, -312500000), (k0, -108932462), (k32, -1000000000)], 2⟩
private def row1491 : Row := ⟨[(k91, -1000000000), (k92, -354166667), (k0, -108932462), (k33, -1000000000)], 4⟩
private def row1502 : Row := ⟨[(k91, 1000000000), (k92, 604166666), (k15, -1000000000)], 2⟩
private def row1504 : Row := ⟨[(k91, 1000000000), (k92, 645833333), (k16, -1000000000)], 2⟩
private def row1506 : Row := ⟨[(k91, 1000000000), (k92, 687500000), (k17, -1000000000)], 0⟩
private def row1508 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1510 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1512 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k93, 1000000000), (k94, 20833333), (k1, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k93, 1000000000), (k94, 62500000), (k2, -1000000000)], 0⟩
private def row1526 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1528 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1534 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1536 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1538 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1540 : Row := ⟨[(k93, 1000000000), (k94, 395833333), (k10, -1000000000)], 2⟩
private def row1547 : Row := ⟨[(k93, -1000000000), (k94, -520833334), (k0, -197802198), (k37, -1000000000)], 4⟩
private def row1551 : Row := ⟨[(k93, -1000000000), (k94, -604166667), (k0, -197802198), (k39, -1000000000)], 4⟩
private def row1553 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -197802198), (k40, -1000000000)], 4⟩
private def row1555 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -197802198), (k41, -1000000000)], 2⟩
private def row1557 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -197802198), (k42, -1000000000)], 4⟩
private def row1559 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -197802198), (k43, -1000000000)], 4⟩
private def row1561 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -197802198), (k44, -1000000000)], 2⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -197802198), (k45, -1000000000)], 4⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -197802198), (k46, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -937500000), (k0, -197802198), (k47, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -979166667), (k0, -197802198), (k48, -1000000000)], 4⟩

def weights : Dual := [(77464162, row15), (100000000, row18), (7394340, row44), (14788680, row1475), (7394340, row1477), (7394340, row1479), (7394340, row1481), (7394340, row1483), (7394340, row1485), (7394340, row1487), (7394340, row1489), (7394340, row1491), (7394340, row1502), (7394340, row1504), (7394340, row1506), (7394340, row1508), (7394340, row1510), (7394340, row1512), (7394340, row1514), (7394340, row1516), (7394340, row1518), (7394340, row1520), (14788680, row1522), (7394340, row1524), (7394340, row1526), (7394340, row1528), (7394340, row1530), (7394340, row1532), (7394340, row1534), (7394340, row1536), (7394340, row1538), (7394340, row1540), (7394340, row1547), (7394340, row1551), (7394340, row1553), (7394340, row1555), (7394340, row1557), (7394340, row1559), (7394340, row1561), (7394340, row1563), (7394340, row1565), (7394340, row1567), (7394340, row1569)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -696168625733297728620 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case35

namespace AmbidextrousSofa.Terminals.Case36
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 38866 47931 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-75000) (-65934) .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1475 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -108932462), (k25, -1000000000)], 4⟩
private def row1477 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1479 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1481 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1485 : Row := ⟨[(k91, -1000000000), (k92, -229166667), (k0, -108932462), (k30, -1000000000)], 4⟩
private def row1487 : Row := ⟨[(k91, -1000000000), (k92, -270833334), (k0, -108932462), (k31, -1000000000)], 4⟩
private def row1508 : Row := ⟨[(k91, 1000000000), (k92, 729166666), (k18, -1000000000)], 2⟩
private def row1510 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1512 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k93, 1000000000), (k94, 20833333), (k1, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k93, 1000000000), (k94, 62500000), (k2, -1000000000)], 0⟩
private def row1526 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1528 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1534 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1536 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1538 : Row := ⟨[(k93, 1000000000), (k94, 354166666), (k9, -1000000000)], 2⟩
private def row1540 : Row := ⟨[(k93, 1000000000), (k94, 395833333), (k10, -1000000000)], 2⟩
private def row1551 : Row := ⟨[(k93, -1000000000), (k94, -604166667), (k0, -250000000), (k39, -1000000000)], 2⟩
private def row1553 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -250000000), (k40, -1000000000)], 2⟩
private def row1555 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -250000000), (k41, -1000000000)], 0⟩
private def row1557 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -250000000), (k42, -1000000000)], 2⟩
private def row1559 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -250000000), (k43, -1000000000)], 2⟩
private def row1561 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -250000000), (k44, -1000000000)], 0⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -250000000), (k45, -1000000000)], 2⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -250000000), (k46, -1000000000)], 2⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -937500000), (k0, -250000000), (k47, -1000000000)], 0⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -979166667), (k0, -250000000), (k48, -1000000000)], 2⟩

def weights : Dual := [(100000000, row15), (73752628, row16), (7239693, row1475), (7239693, row1477), (7239693, row1479), (7239693, row1481), (7239693, row1483), (7239693, row1485), (7239693, row1487), (7239693, row1508), (7239693, row1510), (7239693, row1512), (7239693, row1514), (7239693, row1516), (7239693, row1518), (7239693, row1520), (7239693, row1522), (7239693, row1524), (7239693, row1526), (7239693, row1528), (7239693, row1530), (7239693, row1532), (7239693, row1534), (7239693, row1536), (7239693, row1538), (7239693, row1540), (7239693, row1551), (7239693, row1553), (7239693, row1555), (7239693, row1557), (7239693, row1559), (7239693, row1561), (7239693, row1563), (7239693, row1565), (7239693, row1567), (7239693, row1569)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -781738584502379348344 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case36

namespace AmbidextrousSofa.Terminals.Case37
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-200000) 200000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 38866 47931 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node (-76889) (-75000) .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row17 : Row := ⟨[(k0, 187928000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 213827136⟩
private def row44 : Row := ⟨[(k1, 1000000000), (k25, 1000000000), (k0, -1000000000)], 0⟩
private def row1475 : Row := ⟨[(k91, -1000000000), (k92, -20833334), (k0, -108932462), (k25, -1000000000)], 4⟩
private def row1477 : Row := ⟨[(k91, -1000000000), (k92, -62500000), (k0, -108932462), (k26, -1000000000)], 2⟩
private def row1479 : Row := ⟨[(k91, -1000000000), (k92, -104166667), (k0, -108932462), (k27, -1000000000)], 4⟩
private def row1481 : Row := ⟨[(k91, -1000000000), (k92, -145833334), (k0, -108932462), (k28, -1000000000)], 4⟩
private def row1483 : Row := ⟨[(k91, -1000000000), (k92, -187500000), (k0, -108932462), (k29, -1000000000)], 2⟩
private def row1510 : Row := ⟨[(k91, 1000000000), (k92, 770833333), (k19, -1000000000)], 2⟩
private def row1512 : Row := ⟨[(k91, 1000000000), (k92, 812500000), (k20, -1000000000)], 0⟩
private def row1514 : Row := ⟨[(k91, 1000000000), (k92, 854166666), (k21, -1000000000)], 2⟩
private def row1516 : Row := ⟨[(k91, 1000000000), (k92, 895833333), (k22, -1000000000)], 2⟩
private def row1518 : Row := ⟨[(k91, 1000000000), (k92, 937500000), (k23, -1000000000)], 0⟩
private def row1520 : Row := ⟨[(k91, 1000000000), (k92, 979166666), (k24, -1000000000)], 2⟩
private def row1522 : Row := ⟨[(k93, 1000000000), (k94, 20833333), (k1, -1000000000)], 2⟩
private def row1524 : Row := ⟨[(k93, 1000000000), (k94, 62500000), (k2, -1000000000)], 0⟩
private def row1526 : Row := ⟨[(k93, 1000000000), (k94, 104166666), (k3, -1000000000)], 2⟩
private def row1528 : Row := ⟨[(k93, 1000000000), (k94, 145833333), (k4, -1000000000)], 2⟩
private def row1530 : Row := ⟨[(k93, 1000000000), (k94, 187500000), (k5, -1000000000)], 0⟩
private def row1532 : Row := ⟨[(k93, 1000000000), (k94, 229166666), (k6, -1000000000)], 2⟩
private def row1534 : Row := ⟨[(k93, 1000000000), (k94, 270833333), (k7, -1000000000)], 2⟩
private def row1536 : Row := ⟨[(k93, 1000000000), (k94, 312500000), (k8, -1000000000)], 0⟩
private def row1553 : Row := ⟨[(k93, -1000000000), (k94, -645833334), (k0, -261420172), (k40, -1000000000)], 4⟩
private def row1555 : Row := ⟨[(k93, -1000000000), (k94, -687500000), (k0, -261420172), (k41, -1000000000)], 2⟩
private def row1557 : Row := ⟨[(k93, -1000000000), (k94, -729166667), (k0, -261420172), (k42, -1000000000)], 4⟩
private def row1559 : Row := ⟨[(k93, -1000000000), (k94, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1561 : Row := ⟨[(k93, -1000000000), (k94, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1563 : Row := ⟨[(k93, -1000000000), (k94, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1565 : Row := ⟨[(k93, -1000000000), (k94, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1567 : Row := ⟨[(k93, -1000000000), (k94, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1569 : Row := ⟨[(k93, -1000000000), (k94, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(46656657, row15), (100000000, row17), (6110694, row44), (12221388, row1475), (6110694, row1477), (6110694, row1479), (6110694, row1481), (6110694, row1483), (6110694, row1510), (6110694, row1512), (6110694, row1514), (6110694, row1516), (6110694, row1518), (6110694, row1520), (12221388, row1522), (6110694, row1524), (6110694, row1526), (6110694, row1528), (6110694, row1530), (6110694, row1532), (6110694, row1534), (6110694, row1536), (6110694, row1553), (6110694, row1555), (6110694, row1557), (6110694, row1559), (6110694, row1561), (6110694, row1563), (6110694, row1565), (6110694, row1567), (6110694, row1569)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -820790128269165756316 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Terminals.Case37
