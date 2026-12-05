import AmbidextrousSofa.IntegerDual

namespace AmbidextrousSofa.Pilots.Partial17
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

def variableBox : Box := (.node 20000 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-200000) 200000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 10025 28122 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node 0 61000 .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))) (.node 0 61000 (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) (.node (-76889) (-75000) .zero .zero)) (.node 0 61000 (.node 0 61000 .zero .zero) .zero)) (.node 0 61000 (.node 0 61000 (.node 0 61000 .zero .zero) .zero) (.node 0 61000 (.node 0 61000 .zero .zero) .zero))))))

private def row15 : Row := ⟨[(k0, 121932000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 190728536⟩
private def row16 : Row := ⟨[(k0, 154930000), (k1, 41666666), (k2, 41666666), (k3, 41666666), (k4, 41666666), (k5, 41666666), (k6, 41666666), (k7, 41666666), (k8, 41666666), (k9, 41666666), (k10, 41666666), (k11, 41666666), (k12, 41666666), (k13, 41666666), (k14, 41666666), (k15, 41666666), (k16, 41666666), (k17, 41666666), (k18, 41666666), (k19, 41666666), (k20, 41666666), (k21, 41666666), (k22, 41666666), (k23, 41666666), (k24, 41666666), (k25, 41666666), (k26, 41666666), (k27, 41666666), (k28, 41666666), (k29, 41666666), (k30, 41666666), (k31, 41666666), (k32, 41666666), (k33, 41666666), (k34, 41666666), (k35, 41666666), (k36, 41666666), (k37, 41666666), (k38, 41666666), (k39, 41666666), (k40, 41666666), (k41, 41666666), (k42, 41666666), (k43, 41666666), (k44, 41666666), (k45, 41666666), (k46, 41666666), (k47, 41666666), (k48, 41666666)], 202112846⟩
private def row1799 : Row := ⟨[(k99, -1000000000), (k100, -20833334), (k0, -38787879), (k25, -1000000000)], 4⟩
private def row1801 : Row := ⟨[(k99, -1000000000), (k100, -62500000), (k0, -38787879), (k26, -1000000000)], 2⟩
private def row1803 : Row := ⟨[(k99, -1000000000), (k100, -104166667), (k0, -38787879), (k27, -1000000000)], 4⟩
private def row1805 : Row := ⟨[(k99, -1000000000), (k100, -145833334), (k0, -38787879), (k28, -1000000000)], 4⟩
private def row1807 : Row := ⟨[(k99, -1000000000), (k100, -187500000), (k0, -38787879), (k29, -1000000000)], 2⟩
private def row1809 : Row := ⟨[(k99, -1000000000), (k100, -229166667), (k0, -38787879), (k30, -1000000000)], 4⟩
private def row1811 : Row := ⟨[(k99, -1000000000), (k100, -270833334), (k0, -38787879), (k31, -1000000000)], 4⟩
private def row1813 : Row := ⟨[(k99, -1000000000), (k100, -312500000), (k0, -38787879), (k32, -1000000000)], 2⟩
private def row1815 : Row := ⟨[(k99, -1000000000), (k100, -354166667), (k0, -38787879), (k33, -1000000000)], 4⟩
private def row1821 : Row := ⟨[(k99, -1000000000), (k100, -479166667), (k0, -38787879), (k36, -1000000000)], 4⟩
private def row1822 : Row := ⟨[(k99, 1000000000), (k100, 520833333), (k13, -1000000000)], 2⟩
private def row1824 : Row := ⟨[(k99, 1000000000), (k100, 562500000), (k14, -1000000000)], 0⟩
private def row1826 : Row := ⟨[(k99, 1000000000), (k100, 604166666), (k15, -1000000000)], 2⟩
private def row1832 : Row := ⟨[(k99, 1000000000), (k100, 729166666), (k18, -1000000000)], 2⟩
private def row1834 : Row := ⟨[(k99, 1000000000), (k100, 770833333), (k19, -1000000000)], 2⟩
private def row1836 : Row := ⟨[(k99, 1000000000), (k100, 812500000), (k20, -1000000000)], 0⟩
private def row1838 : Row := ⟨[(k99, 1000000000), (k100, 854166666), (k21, -1000000000)], 2⟩
private def row1840 : Row := ⟨[(k99, 1000000000), (k100, 895833333), (k22, -1000000000)], 2⟩
private def row1842 : Row := ⟨[(k99, 1000000000), (k100, 937500000), (k23, -1000000000)], 0⟩
private def row1844 : Row := ⟨[(k99, 1000000000), (k100, 979166666), (k24, -1000000000)], 2⟩
private def row1846 : Row := ⟨[(k101, 1000000000), (k102, 20833333), (k1, -1000000000)], 2⟩
private def row1848 : Row := ⟨[(k101, 1000000000), (k102, 62500000), (k2, -1000000000)], 0⟩
private def row1850 : Row := ⟨[(k101, 1000000000), (k102, 104166666), (k3, -1000000000)], 2⟩
private def row1852 : Row := ⟨[(k101, 1000000000), (k102, 145833333), (k4, -1000000000)], 2⟩
private def row1854 : Row := ⟨[(k101, 1000000000), (k102, 187500000), (k5, -1000000000)], 0⟩
private def row1856 : Row := ⟨[(k101, 1000000000), (k102, 229166666), (k6, -1000000000)], 2⟩
private def row1858 : Row := ⟨[(k101, 1000000000), (k102, 270833333), (k7, -1000000000)], 2⟩
private def row1860 : Row := ⟨[(k101, 1000000000), (k102, 312500000), (k8, -1000000000)], 0⟩
private def row1862 : Row := ⟨[(k101, 1000000000), (k102, 354166666), (k9, -1000000000)], 2⟩
private def row1864 : Row := ⟨[(k101, 1000000000), (k102, 395833333), (k10, -1000000000)], 2⟩
private def row1875 : Row := ⟨[(k101, -1000000000), (k102, -604166667), (k0, -261420172), (k39, -1000000000)], 4⟩
private def row1877 : Row := ⟨[(k101, -1000000000), (k102, -645833334), (k0, -261420172), (k40, -1000000000)], 4⟩
private def row1879 : Row := ⟨[(k101, -1000000000), (k102, -687500000), (k0, -261420172), (k41, -1000000000)], 2⟩
private def row1881 : Row := ⟨[(k101, -1000000000), (k102, -729166667), (k0, -261420172), (k42, -1000000000)], 4⟩
private def row1883 : Row := ⟨[(k101, -1000000000), (k102, -770833334), (k0, -261420172), (k43, -1000000000)], 4⟩
private def row1885 : Row := ⟨[(k101, -1000000000), (k102, -812500000), (k0, -261420172), (k44, -1000000000)], 2⟩
private def row1887 : Row := ⟨[(k101, -1000000000), (k102, -854166667), (k0, -261420172), (k45, -1000000000)], 4⟩
private def row1889 : Row := ⟨[(k101, -1000000000), (k102, -895833334), (k0, -261420172), (k46, -1000000000)], 4⟩
private def row1891 : Row := ⟨[(k101, -1000000000), (k102, -937500000), (k0, -261420172), (k47, -1000000000)], 2⟩
private def row1893 : Row := ⟨[(k101, -1000000000), (k102, -979166667), (k0, -261420172), (k48, -1000000000)], 4⟩

def weights : Dual := [(100000000, row15), (10570830, row16), (4607118, row1799), (4607118, row1801), (4607118, row1803), (4607118, row1805), (4607118, row1807), (4607118, row1809), (4607118, row1811), (4607118, row1813), (4607118, row1815), (4607118, row1821), (4607118, row1822), (4607118, row1824), (4607118, row1826), (4607118, row1832), (4607118, row1834), (4607118, row1836), (4607118, row1838), (4607118, row1840), (4607118, row1842), (4607118, row1844), (4607118, row1846), (4607118, row1848), (4607118, row1850), (4607118, row1852), (4607118, row1854), (4607118, row1856), (4607118, row1858), (4607118, row1860), (4607118, row1862), (4607118, row1864), (4607118, row1875), (4607118, row1877), (4607118, row1879), (4607118, row1881), (4607118, row1883), (4607118, row1885), (4607118, row1887), (4607118, row1889), (4607118, row1891), (4607118, row1893)]

theorem upper_eq : upper weights variableBox 100000 0 [] = -148703226440105914350 := by decide

theorem rows_inconsistent :
    ¬ ∃ x, InBox variableBox x ∧
      ∀ t ∈ weights, eval x t.2.terms ≤ (100000 : ℝ) * t.2.rhs := by
  apply infeasible_of_negative weights variableBox 100000
  rw [upper_eq]
  decide

end AmbidextrousSofa.Pilots.Partial17
