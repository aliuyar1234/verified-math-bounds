import Dobrowolski.Auxiliary.Bounds

/-! Dyadic intervals for the nine auxiliary polynomials. Each terminal
declaration checks at most ten accepted subintervals. Each join checks that
the two children meet at the midpoint. -/

namespace Dobrowolski.Auxiliary

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

private theorem realCell1 : covers terms (17817/100000) 0 (1/8) 6 = true :=
  by decide +kernel

private theorem realCell2 : covers terms (17817/100000) (1/8) (9/64) 3 = true :=
  by decide +kernel

private theorem realCell3 : covers terms (17817/100000) (9/64) (5/32) 3 = true :=
  by decide +kernel

private theorem realCell4 : covers terms (17817/100000) (1/8) (5/32) 4 = true :=
  covers_join (m := (9/64)) (by norm_num) realCell2 realCell3

private theorem realCell5 : covers terms (17817/100000) (5/32) (3/16) 4 = true :=
  by decide +kernel

private theorem realCell6 : covers terms (17817/100000) (1/8) (3/16) 5 = true :=
  covers_join (m := (5/32)) (by norm_num) realCell4 realCell5

private theorem realCell7 : covers terms (17817/100000) (3/16) (7/32) 4 = true :=
  by decide +kernel

private theorem realCell8 : covers terms (17817/100000) (7/32) (1/4) 4 = true :=
  by decide +kernel

private theorem realCell9 : covers terms (17817/100000) (3/16) (1/4) 5 = true :=
  covers_join (m := (7/32)) (by norm_num) realCell7 realCell8

private theorem realCell10 : covers terms (17817/100000) (1/8) (1/4) 6 = true :=
  covers_join (m := (3/16)) (by norm_num) realCell6 realCell9

private theorem realCell11 : covers terms (17817/100000) 0 (1/4) 7 = true :=
  covers_join (m := (1/8)) (by norm_num) realCell1 realCell10

private theorem realCell12 : covers terms (17817/100000) (1/4) (17/64) 3 = true :=
  by decide +kernel

private theorem realCell13 : covers terms (17817/100000) (17/64) (9/32) 3 = true :=
  by decide +kernel

private theorem realCell14 : covers terms (17817/100000) (1/4) (9/32) 4 = true :=
  covers_join (m := (17/64)) (by norm_num) realCell12 realCell13

private theorem realCell15 : covers terms (17817/100000) (9/32) (5/16) 4 = true :=
  by decide +kernel

private theorem realCell16 : covers terms (17817/100000) (1/4) (5/16) 5 = true :=
  covers_join (m := (9/32)) (by norm_num) realCell14 realCell15

private theorem realCell17 : covers terms (17817/100000) (5/16) (3/8) 5 = true :=
  by decide +kernel

private theorem realCell18 : covers terms (17817/100000) (1/4) (3/8) 6 = true :=
  covers_join (m := (5/16)) (by norm_num) realCell16 realCell17

private theorem realCell19 : covers terms (17817/100000) (3/8) (7/16) 5 = true :=
  by decide +kernel

private theorem realCell20 : covers terms (17817/100000) (7/16) (15/32) 4 = true :=
  by decide +kernel

private theorem realCell21 : covers terms (17817/100000) (15/32) (31/64) 3 = true :=
  by decide +kernel

private theorem realCell22 : covers terms (17817/100000) (31/64) (1/2) 3 = true :=
  by decide +kernel

private theorem realCell23 : covers terms (17817/100000) (15/32) (1/2) 4 = true :=
  covers_join (m := (31/64)) (by norm_num) realCell21 realCell22

private theorem realCell24 : covers terms (17817/100000) (7/16) (1/2) 5 = true :=
  covers_join (m := (15/32)) (by norm_num) realCell20 realCell23

private theorem realCell25 : covers terms (17817/100000) (3/8) (1/2) 6 = true :=
  covers_join (m := (7/16)) (by norm_num) realCell19 realCell24

private theorem realCell26 : covers terms (17817/100000) (1/4) (1/2) 7 = true :=
  covers_join (m := (3/8)) (by norm_num) realCell18 realCell25

private theorem realCell27 : covers terms (17817/100000) 0 (1/2) 8 = true :=
  covers_join (m := (1/4)) (by norm_num) realCell11 realCell26

private theorem realCell28 : covers terms (17817/100000) (1/2) (33/64) 3 = true :=
  by decide +kernel

private theorem realCell29 : covers terms (17817/100000) (33/64) (17/32) 3 = true :=
  by decide +kernel

private theorem realCell30 : covers terms (17817/100000) (1/2) (17/32) 4 = true :=
  covers_join (m := (33/64)) (by norm_num) realCell28 realCell29

private theorem realCell31 : covers terms (17817/100000) (17/32) (9/16) 4 = true :=
  by decide +kernel

private theorem realCell32 : covers terms (17817/100000) (1/2) (9/16) 5 = true :=
  covers_join (m := (17/32)) (by norm_num) realCell30 realCell31

private theorem realCell33 : covers terms (17817/100000) (9/16) (19/32) 4 = true :=
  by decide +kernel

private theorem realCell34 : covers terms (17817/100000) (19/32) (39/64) 3 = true :=
  by decide +kernel

private theorem realCell35 : covers terms (17817/100000) (39/64) (5/8) 3 = true :=
  by decide +kernel

private theorem realCell36 : covers terms (17817/100000) (19/32) (5/8) 4 = true :=
  covers_join (m := (39/64)) (by norm_num) realCell34 realCell35

private theorem realCell37 : covers terms (17817/100000) (9/16) (5/8) 5 = true :=
  covers_join (m := (19/32)) (by norm_num) realCell33 realCell36

private theorem realCell38 : covers terms (17817/100000) (1/2) (5/8) 6 = true :=
  covers_join (m := (9/16)) (by norm_num) realCell32 realCell37

private theorem realCell39 : covers terms (17817/100000) (5/8) (41/64) 3 = true :=
  by decide +kernel

private theorem realCell40 : covers terms (17817/100000) (41/64) (21/32) 3 = true :=
  by decide +kernel

private theorem realCell41 : covers terms (17817/100000) (5/8) (21/32) 4 = true :=
  covers_join (m := (41/64)) (by norm_num) realCell39 realCell40

private theorem realCell42 : covers terms (17817/100000) (21/32) (11/16) 4 = true :=
  by decide +kernel

private theorem realCell43 : covers terms (17817/100000) (5/8) (11/16) 5 = true :=
  covers_join (m := (21/32)) (by norm_num) realCell41 realCell42

private theorem realCell44 : covers terms (17817/100000) (11/16) (3/4) 5 = true :=
  by decide +kernel

private theorem realCell45 : covers terms (17817/100000) (5/8) (3/4) 6 = true :=
  covers_join (m := (11/16)) (by norm_num) realCell43 realCell44

private theorem realCell46 : covers terms (17817/100000) (1/2) (3/4) 7 = true :=
  covers_join (m := (5/8)) (by norm_num) realCell38 realCell45

private theorem realCell47 : covers terms (17817/100000) (3/4) 1 7 = true :=
  by decide +kernel

private theorem realCell48 : covers terms (17817/100000) (1/2) 1 8 = true :=
  covers_join (m := (3/4)) (by norm_num) realCell46 realCell47

private theorem realCell49 : covers terms (17817/100000) 0 1 9 = true :=
  covers_join (m := (1/2)) (by norm_num) realCell27 realCell48

private theorem realCell50 : covers terms (17817/100000) 1 (5/4) 7 = true :=
  by decide +kernel

private theorem realCell51 : covers terms (17817/100000) (5/4) (11/8) 6 = true :=
  by decide +kernel

private theorem realCell52 : covers terms (17817/100000) (11/8) (3/2) 6 = true :=
  by decide +kernel

private theorem realCell53 : covers terms (17817/100000) (5/4) (3/2) 7 = true :=
  covers_join (m := (11/8)) (by norm_num) realCell51 realCell52

private theorem realCell54 : covers terms (17817/100000) 1 (3/2) 8 = true :=
  covers_join (m := (5/4)) (by norm_num) realCell50 realCell53

private theorem realCell55 : covers terms (17817/100000) (3/2) (13/8) 6 = true :=
  by decide +kernel

private theorem realCell56 : covers terms (17817/100000) (13/8) (53/32) 4 = true :=
  by decide +kernel

private theorem realCell57 : covers terms (17817/100000) (53/32) (27/16) 4 = true :=
  by decide +kernel

private theorem realCell58 : covers terms (17817/100000) (13/8) (27/16) 5 = true :=
  covers_join (m := (53/32)) (by norm_num) realCell56 realCell57

private theorem realCell59 : covers terms (17817/100000) (27/16) (109/64) 3 = true :=
  by decide +kernel

private theorem realCell60 : covers terms (17817/100000) (109/64) (55/32) 3 = true :=
  by decide +kernel

private theorem realCell61 : covers terms (17817/100000) (27/16) (55/32) 4 = true :=
  covers_join (m := (109/64)) (by norm_num) realCell59 realCell60

private theorem realCell62 : covers terms (17817/100000) (55/32) (7/4) 4 = true :=
  by decide +kernel

private theorem realCell63 : covers terms (17817/100000) (27/16) (7/4) 5 = true :=
  covers_join (m := (55/32)) (by norm_num) realCell61 realCell62

private theorem realCell64 : covers terms (17817/100000) (13/8) (7/4) 6 = true :=
  covers_join (m := (27/16)) (by norm_num) realCell58 realCell63

private theorem realCell65 : covers terms (17817/100000) (3/2) (7/4) 7 = true :=
  covers_join (m := (13/8)) (by norm_num) realCell55 realCell64

private theorem realCell66 : covers terms (17817/100000) (7/4) (57/32) 4 = true :=
  by decide +kernel

private theorem realCell67 : covers terms (17817/100000) (57/32) (29/16) 4 = true :=
  by decide +kernel

private theorem realCell68 : covers terms (17817/100000) (7/4) (29/16) 5 = true :=
  covers_join (m := (57/32)) (by norm_num) realCell66 realCell67

private theorem realCell69 : covers terms (17817/100000) (29/16) (15/8) 5 = true :=
  by decide +kernel

private theorem realCell70 : covers terms (17817/100000) (7/4) (15/8) 6 = true :=
  covers_join (m := (29/16)) (by norm_num) realCell68 realCell69

private theorem realCell71 : covers terms (17817/100000) (15/8) 2 6 = true :=
  by decide +kernel

private theorem realCell72 : covers terms (17817/100000) (7/4) 2 7 = true :=
  covers_join (m := (15/8)) (by norm_num) realCell70 realCell71

private theorem realCell73 : covers terms (17817/100000) (3/2) 2 8 = true :=
  covers_join (m := (7/4)) (by norm_num) realCell65 realCell72

private theorem realCell74 : covers terms (17817/100000) 1 2 9 = true :=
  covers_join (m := (3/2)) (by norm_num) realCell54 realCell73

private theorem realCell75 : covers terms (17817/100000) 0 2 10 = true :=
  covers_join (m := 1) (by norm_num) realCell49 realCell74

private theorem realCell76 : covers terms (17817/100000) 2 (17/8) 6 = true :=
  by decide +kernel

private theorem realCell77 : covers terms (17817/100000) (17/8) (35/16) 5 = true :=
  by decide +kernel

private theorem realCell78 : covers terms (17817/100000) (35/16) (71/32) 4 = true :=
  by decide +kernel

private theorem realCell79 : covers terms (17817/100000) (71/32) (9/4) 4 = true :=
  by decide +kernel

private theorem realCell80 : covers terms (17817/100000) (35/16) (9/4) 5 = true :=
  covers_join (m := (71/32)) (by norm_num) realCell78 realCell79

private theorem realCell81 : covers terms (17817/100000) (17/8) (9/4) 6 = true :=
  covers_join (m := (35/16)) (by norm_num) realCell77 realCell80

private theorem realCell82 : covers terms (17817/100000) 2 (9/4) 7 = true :=
  covers_join (m := (17/8)) (by norm_num) realCell76 realCell81

private theorem realCell83 : covers terms (17817/100000) (9/4) (73/32) 4 = true :=
  by decide +kernel

private theorem realCell84 : covers terms (17817/100000) (73/32) (37/16) 4 = true :=
  by decide +kernel

private theorem realCell85 : covers terms (17817/100000) (9/4) (37/16) 5 = true :=
  covers_join (m := (73/32)) (by norm_num) realCell83 realCell84

private theorem realCell86 : covers terms (17817/100000) (37/16) (19/8) 5 = true :=
  by decide +kernel

private theorem realCell87 : covers terms (17817/100000) (9/4) (19/8) 6 = true :=
  covers_join (m := (37/16)) (by norm_num) realCell85 realCell86

private theorem realCell88 : covers terms (17817/100000) (19/8) (5/2) 6 = true :=
  by decide +kernel

private theorem realCell89 : covers terms (17817/100000) (9/4) (5/2) 7 = true :=
  covers_join (m := (19/8)) (by norm_num) realCell87 realCell88

private theorem realCell90 : covers terms (17817/100000) 2 (5/2) 8 = true :=
  covers_join (m := (9/4)) (by norm_num) realCell82 realCell89

private theorem realCell91 : covers terms (17817/100000) (5/2) (11/4) 7 = true :=
  by decide +kernel

private theorem realCell92 : covers terms (17817/100000) (11/4) 3 7 = true :=
  by decide +kernel

private theorem realCell93 : covers terms (17817/100000) (5/2) 3 8 = true :=
  covers_join (m := (11/4)) (by norm_num) realCell91 realCell92

private theorem realCell94 : covers terms (17817/100000) 2 3 9 = true :=
  covers_join (m := (5/2)) (by norm_num) realCell90 realCell93

private theorem realCell95 : covers terms (17817/100000) 3 (25/8) 6 = true :=
  by decide +kernel

private theorem realCell96 : covers terms (17817/100000) (25/8) (13/4) 6 = true :=
  by decide +kernel

private theorem realCell97 : covers terms (17817/100000) 3 (13/4) 7 = true :=
  covers_join (m := (25/8)) (by norm_num) realCell95 realCell96

private theorem realCell98 : covers terms (17817/100000) (13/4) (7/2) 7 = true :=
  by decide +kernel

private theorem realCell99 : covers terms (17817/100000) 3 (7/2) 8 = true :=
  covers_join (m := (13/4)) (by norm_num) realCell97 realCell98

private theorem realCell100 : covers terms (17817/100000) (7/2) (57/16) 5 = true :=
  by decide +kernel

private theorem realCell101 : covers terms (17817/100000) (57/16) (29/8) 5 = true :=
  by decide +kernel

private theorem realCell102 : covers terms (17817/100000) (7/2) (29/8) 6 = true :=
  covers_join (m := (57/16)) (by norm_num) realCell100 realCell101

private theorem realCell103 : covers terms (17817/100000) (29/8) (59/16) 5 = true :=
  by decide +kernel

private theorem realCell104 : covers terms (17817/100000) (59/16) (15/4) 5 = true :=
  by decide +kernel

private theorem realCell105 : covers terms (17817/100000) (29/8) (15/4) 6 = true :=
  covers_join (m := (59/16)) (by norm_num) realCell103 realCell104

private theorem realCell106 : covers terms (17817/100000) (7/2) (15/4) 7 = true :=
  covers_join (m := (29/8)) (by norm_num) realCell102 realCell105

private theorem realCell107 : covers terms (17817/100000) (15/4) (61/16) 5 = true :=
  by decide +kernel

private theorem realCell108 : covers terms (17817/100000) (61/16) (31/8) 5 = true :=
  by decide +kernel

private theorem realCell109 : covers terms (17817/100000) (15/4) (31/8) 6 = true :=
  covers_join (m := (61/16)) (by norm_num) realCell107 realCell108

private theorem realCell110 : covers terms (17817/100000) (31/8) 4 6 = true :=
  by decide +kernel

private theorem realCell111 : covers terms (17817/100000) (15/4) 4 7 = true :=
  covers_join (m := (31/8)) (by norm_num) realCell109 realCell110

private theorem realCell112 : covers terms (17817/100000) (7/2) 4 8 = true :=
  covers_join (m := (15/4)) (by norm_num) realCell106 realCell111

private theorem realCell113 : covers terms (17817/100000) 3 4 9 = true :=
  covers_join (m := (7/2)) (by norm_num) realCell99 realCell112

private theorem realCell114 : covers terms (17817/100000) 2 4 10 = true :=
  covers_join (m := 3) (by norm_num) realCell94 realCell113

private theorem realCell115 : covers terms (17817/100000) 0 4 11 = true :=
  covers_join (m := 2) (by norm_num) realCell75 realCell114

private theorem realCell116 : covers terms (17817/100000) 4 (9/2) 8 = true :=
  by decide +kernel

private theorem realCell117 : covers terms (17817/100000) (9/2) 5 8 = true :=
  by decide +kernel

private theorem realCell118 : covers terms (17817/100000) 4 5 9 = true :=
  covers_join (m := (9/2)) (by norm_num) realCell116 realCell117

private theorem realCell119 : covers terms (17817/100000) 5 6 9 = true :=
  by decide +kernel

private theorem realCell120 : covers terms (17817/100000) 4 6 10 = true :=
  covers_join (m := 5) (by norm_num) realCell118 realCell119

private theorem realCell121 : covers terms (17817/100000) 6 8 10 = true :=
  by decide +kernel

private theorem realCell122 : covers terms (17817/100000) 4 8 11 = true :=
  covers_join (m := 6) (by norm_num) realCell120 realCell121

private theorem realCell123 : covers terms (17817/100000) 0 8 12 = true :=
  covers_join (m := 4) (by norm_num) realCell115 realCell122

private theorem realCell124 : covers terms (17817/100000) 8 16 12 = true :=
  by decide +kernel

private theorem realCell125 : covers terms (17817/100000) 0 16 13 = true :=
  covers_join (m := 8) (by norm_num) realCell123 realCell124

private theorem realCell126 : covers terms (17817/100000) 16 32 13 = true :=
  by decide +kernel

theorem real_cover : covers terms (17817/100000) 0 32 14 = true :=
  covers_join (m := 16) (by norm_num) realCell125 realCell126

private theorem complexCell1 : covers absoluteTerms (140494/100000) 0 1 9 = true :=
  by decide +kernel

private theorem complexCell2 : covers absoluteTerms (140494/100000) 1 (5/4) 7 = true :=
  by decide +kernel

private theorem complexCell3 : covers absoluteTerms (140494/100000) (5/4) (11/8) 6 = true :=
  by decide +kernel

private theorem complexCell4 : covers absoluteTerms (140494/100000) (11/8) (23/16) 5 = true :=
  by decide +kernel

private theorem complexCell5 : covers absoluteTerms (140494/100000) (23/16) (3/2) 5 = true :=
  by decide +kernel

private theorem complexCell6 : covers absoluteTerms (140494/100000) (11/8) (3/2) 6 = true :=
  covers_join (m := (23/16)) (by norm_num) complexCell4 complexCell5

private theorem complexCell7 : covers absoluteTerms (140494/100000) (5/4) (3/2) 7 = true :=
  covers_join (m := (11/8)) (by norm_num) complexCell3 complexCell6

private theorem complexCell8 : covers absoluteTerms (140494/100000) 1 (3/2) 8 = true :=
  covers_join (m := (5/4)) (by norm_num) complexCell2 complexCell7

private theorem complexCell9 : covers absoluteTerms (140494/100000) (3/2) (25/16) 5 = true :=
  by decide +kernel

private theorem complexCell10 : covers absoluteTerms (140494/100000) (25/16) (13/8) 5 = true :=
  by decide +kernel

private theorem complexCell11 : covers absoluteTerms (140494/100000) (3/2) (13/8) 6 = true :=
  covers_join (m := (25/16)) (by norm_num) complexCell9 complexCell10

private theorem complexCell12 : covers absoluteTerms (140494/100000) (13/8) (7/4) 6 = true :=
  by decide +kernel

private theorem complexCell13 : covers absoluteTerms (140494/100000) (3/2) (7/4) 7 = true :=
  covers_join (m := (13/8)) (by norm_num) complexCell11 complexCell12

private theorem complexCell14 : covers absoluteTerms (140494/100000) (7/4) (15/8) 6 = true :=
  by decide +kernel

private theorem complexCell15 : covers absoluteTerms (140494/100000) (15/8) 2 6 = true :=
  by decide +kernel

private theorem complexCell16 : covers absoluteTerms (140494/100000) (7/4) 2 7 = true :=
  covers_join (m := (15/8)) (by norm_num) complexCell14 complexCell15

private theorem complexCell17 : covers absoluteTerms (140494/100000) (3/2) 2 8 = true :=
  covers_join (m := (7/4)) (by norm_num) complexCell13 complexCell16

private theorem complexCell18 : covers absoluteTerms (140494/100000) 1 2 9 = true :=
  covers_join (m := (3/2)) (by norm_num) complexCell8 complexCell17

private theorem complexCell19 : covers absoluteTerms (140494/100000) 0 2 10 = true :=
  covers_join (m := 1) (by norm_num) complexCell1 complexCell18

private theorem complexCell20 : covers absoluteTerms (140494/100000) 2 4 10 = true :=
  by decide +kernel

private theorem complexCell21 : covers absoluteTerms (140494/100000) 0 4 11 = true :=
  covers_join (m := 2) (by norm_num) complexCell19 complexCell20

private theorem complexCell22 : covers absoluteTerms (140494/100000) 4 8 11 = true :=
  by decide +kernel

private theorem complexCell23 : covers absoluteTerms (140494/100000) 0 8 12 = true :=
  covers_join (m := 4) (by norm_num) complexCell21 complexCell22

private theorem complexCell24 : covers absoluteTerms (140494/100000) 8 16 12 = true :=
  by decide +kernel

private theorem complexCell25 : covers absoluteTerms (140494/100000) 0 16 13 = true :=
  covers_join (m := 8) (by norm_num) complexCell23 complexCell24

private theorem complexCell26 : covers absoluteTerms (140494/100000) 16 32 13 = true :=
  by decide +kernel

theorem complex_cover : covers absoluteTerms (140494/100000) 0 32 14 = true :=
  covers_join (m := 16) (by norm_num) complexCell25 complexCell26

end Dobrowolski.Auxiliary
