import Dobrowolski.Certificates.OrdinaryCell

namespace Dobrowolski.Certificates

open Set Real Polynomial OrbitDescent

private def profile0 : PrimeProfile := ⟨16,[(5,1), (7,2), (11,3), (13,3), (17,3), (19,3), (23,2), (29,1), (31,1)]⟩
private def stats0 : PrimeProfile.Stats := ⟨35,321,303,1832⟩
private theorem check0 : profile0.checks stats0 := by decide +kernel

private def profile1 : PrimeProfile := ⟨24,[(5,1), (7,3), (11,4), (13,4), (17,4), (19,4), (23,4), (29,3), (31,2), (37,1)]⟩
private def stats1 : PrimeProfile.Stats := ⟨54,568,680,4596⟩
private theorem check1 : profile1.checks stats1 := by decide +kernel

private def profile2 : PrimeProfile := ⟨32,[(5,2), (7,4), (11,5), (13,6), (17,6), (19,6), (23,5), (29,4), (31,3), (37,1)]⟩
private def stats2 : PrimeProfile.Stats := ⟨74,780,1228,8495⟩
private theorem check2 : profile2.checks stats2 := by decide +kernel

private def profile3 : PrimeProfile := ⟨64,[(5,4), (7,7), (11,11), (13,11), (17,12), (19,11), (23,10), (29,7), (31,6), (37,3), (41,1)]⟩
private def stats3 : PrimeProfile.Stats := ⟨147,1581,4863,33968⟩
private theorem check3 : profile3.checks stats3 := by decide +kernel

private def profile4 : PrimeProfile := ⟨64,[(5,4), (7,7), (11,10), (13,11), (17,11), (19,11), (23,10), (29,8), (31,7), (37,4), (41,2), (43,1)]⟩
private def stats4 : PrimeProfile.Stats := ⟨150,1734,4858,36137⟩
private theorem check4 : profile4.checks stats4 := by decide +kernel

private def profile5 : PrimeProfile := ⟨64,[(7,1), (11,1), (13,2), (17,2), (19,2), (23,3), (29,3), (31,3), (37,4), (41,4), (43,4), (47,4), (53,4), (59,4), (61,4), (67,4), (71,4), (73,4), (79,4), (83,4), (89,5), (97,5), (101,5), (103,5), (107,5), (109,5), (113,5), (127,5), (131,5), (137,5), (139,5), (149,5), (151,5), (157,5), (163,5), (167,5), (173,5), (179,5), (181,5), (191,5), (193,5), (197,5), (199,5), (211,5), (223,4), (227,4), (229,4), (233,4), (239,4), (241,4), (251,4), (257,4), (263,4), (269,4), (271,4), (277,4), (281,4), (283,4), (293,4), (307,4), (311,4), (313,4), (317,4), (331,4), (337,4), (347,4), (349,4), (353,4), (359,3), (367,3), (373,3), (379,3), (383,3), (389,3), (397,3), (401,3), (409,3), (419,3), (421,3), (431,3), (433,3), (439,3), (443,3), (449,3), (457,2), (461,2), (463,2), (467,2), (479,2), (487,2), (491,2), (499,2), (503,2), (509,2), (521,2), (523,2), (541,2), (547,2), (557,1), (563,1), (569,1), (571,1), (577,1), (587,1), (593,1), (599,1), (601,1), (607,1), (613,1), (617,1), (619,1), (631,1), (641,1)]⟩
private def stats5 : PrimeProfile.Stats := ⟨436,90630,5528,336461⟩
private theorem check5 : profile5.checks stats5 := by decide +kernel

private def profile6 : PrimeProfile := ⟨48,[(11,1), (13,1), (17,1), (19,1), (23,2), (29,2), (31,2), (37,2), (41,2), (43,2), (47,2), (53,3), (59,3), (61,3), (67,3), (71,3), (73,3), (79,3), (83,3), (89,3), (97,3), (101,3), (103,3), (107,3), (109,3), (113,3), (127,3), (131,3), (137,3), (139,3), (149,3), (151,3), (157,3), (163,3), (167,3), (173,3), (179,3), (181,3), (191,3), (193,3), (197,3), (199,3), (211,3), (223,3), (227,3), (229,3), (233,3), (239,3), (241,3), (251,3), (257,3), (263,3), (269,3), (271,3), (277,3), (281,3), (283,3), (293,3), (307,3), (311,3), (313,3), (317,3), (331,3), (337,3), (347,3), (349,3), (353,3), (359,3), (367,3), (373,3), (379,3), (383,3), (389,3), (397,3), (401,3), (409,3), (419,3), (421,3), (431,2), (433,2), (439,2), (443,2), (449,2), (457,2), (461,2), (463,2), (467,2), (479,2), (487,2), (491,2), (499,2), (503,2), (509,2), (521,2), (523,2), (541,2), (547,2), (557,2), (563,2), (569,2), (571,2), (577,2), (587,2), (593,2), (599,2), (601,2), (607,2), (613,2), (617,2), (619,2), (631,2), (641,2), (643,2), (647,1), (653,1), (659,1), (661,1), (673,1), (677,1), (683,1), (691,1), (701,1), (709,1), (719,1), (727,1), (733,1), (739,1), (743,1), (751,1), (757,1), (761,1), (769,1), (773,1), (787,1), (797,1), (809,1), (811,1), (821,1), (823,1), (827,1)]⟩
private def stats6 : PrimeProfile.Stats := ⟨364,103600,3106,228009⟩
private theorem check6 : profile6.checks stats6 := by decide +kernel

private def profile7 : PrimeProfile := ⟨64,[(11,1), (13,1), (17,1), (19,1), (23,2), (29,2), (31,2), (37,2), (41,2), (43,2), (47,2), (53,2), (59,2), (61,3), (67,3), (71,3), (73,3), (79,3), (83,3), (89,3), (97,3), (101,3), (103,3), (107,3), (109,3), (113,3), (127,3), (131,3), (137,3), (139,3), (149,3), (151,3), (157,3), (163,3), (167,3), (173,3), (179,3), (181,3), (191,3), (193,3), (197,3), (199,3), (211,3), (223,3), (227,3), (229,3), (233,3), (239,3), (241,3), (251,4), (257,4), (263,4), (269,4), (271,4), (277,4), (281,4), (283,4), (293,4), (307,4), (311,4), (313,4), (317,4), (331,3), (337,3), (347,3), (349,3), (353,3), (359,3), (367,3), (373,3), (379,3), (383,3), (389,3), (397,3), (401,3), (409,3), (419,3), (421,3), (431,3), (433,3), (439,3), (443,3), (449,3), (457,3), (461,3), (463,3), (467,3), (479,3), (487,3), (491,3), (499,3), (503,3), (509,3), (521,3), (523,3), (541,3), (547,3), (557,3), (563,3), (569,3), (571,3), (577,3), (587,3), (593,3), (599,3), (601,3), (607,3), (613,3), (617,3), (619,3), (631,3), (641,3), (643,3), (647,3), (653,3), (659,3), (661,3), (673,3), (677,3), (683,3), (691,3), (701,3), (709,3), (719,3), (727,3), (733,3), (739,3), (743,3), (751,3), (757,3), (761,3), (769,3), (773,3), (787,2), (797,2), (809,2), (811,2), (821,2), (823,2), (827,2), (829,2), (839,2), (853,2), (857,2), (859,2), (863,2), (877,2), (881,2), (883,2), (887,2), (907,2), (911,2), (919,2), (929,2), (937,2), (941,2), (947,2), (953,2), (967,2), (971,2), (977,2), (983,2), (991,2), (997,2), (1009,2), (1013,2), (1019,2), (1021,2), (1031,2), (1033,2), (1039,2), (1049,2), (1051,2), (1061,2), (1063,2), (1069,2), (1087,2), (1091,2), (1093,2), (1097,2), (1103,2), (1109,2), (1117,2), (1123,2), (1129,1), (1151,1), (1153,1), (1163,1), (1171,1), (1181,1), (1187,1), (1193,1), (1201,1), (1213,1), (1217,1), (1223,1), (1229,1), (1231,1), (1237,1), (1249,1), (1259,1), (1277,1), (1279,1), (1283,1), (1289,1), (1291,1), (1297,1), (1301,1), (1303,1), (1307,1), (1319,1), (1321,1), (1327,1), (1361,1), (1367,1), (1373,1), (1381,1), (1399,1)]⟩
private def stats7 : PrimeProfile.Stats := ⟨595,289389,5545,562521⟩
private theorem check7 : profile7.checks stats7 := by decide +kernel

private def profile8 : PrimeProfile := ⟨48,[(17,1), (19,1), (23,1), (29,1), (31,1), (37,1), (41,1), (43,1), (47,1), (53,1), (59,1), (61,1), (67,1), (71,1), (73,1), (79,2), (83,2), (89,2), (97,2), (101,2), (103,2), (107,2), (109,2), (113,2), (127,2), (131,2), (137,2), (139,2), (149,2), (151,2), (157,2), (163,2), (167,2), (173,2), (179,2), (181,2), (191,2), (193,2), (197,2), (199,2), (211,2), (223,2), (227,2), (229,2), (233,2), (239,2), (241,2), (251,2), (257,2), (263,2), (269,2), (271,2), (277,2), (281,2), (283,2), (293,2), (307,2), (311,2), (313,2), (317,2), (331,2), (337,2), (347,2), (349,2), (353,2), (359,2), (367,2), (373,2), (379,2), (383,2), (389,2), (397,2), (401,2), (409,2), (419,2), (421,2), (431,2), (433,2), (439,2), (443,2), (449,2), (457,2), (461,2), (463,2), (467,2), (479,2), (487,2), (491,2), (499,2), (503,2), (509,2), (521,2), (523,2), (541,2), (547,2), (557,2), (563,2), (569,2), (571,2), (577,2), (587,2), (593,2), (599,2), (601,2), (607,2), (613,2), (617,2), (619,2), (631,2), (641,2), (643,2), (647,2), (653,2), (659,2), (661,2), (673,2), (677,2), (683,2), (691,2), (701,2), (709,2), (719,2), (727,2), (733,2), (739,2), (743,2), (751,2), (757,2), (761,2), (769,2), (773,2), (787,2), (797,2), (809,2), (811,2), (821,2), (823,2), (827,2), (829,2), (839,2), (853,2), (857,2), (859,2), (863,2), (877,2), (881,2), (883,2), (887,2), (907,2), (911,2), (919,2), (929,2), (937,2), (941,2), (947,2), (953,2), (967,2), (971,2), (977,2), (983,2), (991,2), (997,2), (1009,2), (1013,2), (1019,2), (1021,2), (1031,2), (1033,2), (1039,2), (1049,2), (1051,2), (1061,2), (1063,2), (1069,2), (1087,2), (1091,2), (1093,2), (1097,2), (1103,2), (1109,2), (1117,2), (1123,2), (1129,2), (1151,2), (1153,2), (1163,2), (1171,2), (1181,2), (1187,2), (1193,2), (1201,2), (1213,2), (1217,2), (1223,2), (1229,2), (1231,2), (1237,2), (1249,2), (1259,2), (1277,2), (1279,2), (1283,2), (1289,2), (1291,2), (1297,2), (1301,2), (1303,2), (1307,2), (1319,2), (1321,2), (1327,2), (1361,2), (1367,2), (1373,2), (1381,1), (1399,1), (1409,1), (1423,1), (1427,1), (1429,1), (1433,1), (1439,1), (1447,1), (1451,1), (1453,1), (1459,1), (1471,1), (1481,1), (1483,1), (1487,1), (1489,1), (1493,1), (1499,1), (1511,1), (1523,1), (1531,1), (1543,1), (1549,1), (1553,1), (1559,1), (1567,1), (1571,1), (1579,1), (1583,1), (1597,1), (1601,1), (1607,1), (1609,1), (1613,1), (1619,1), (1621,1), (1627,1), (1637,1), (1657,1), (1663,1), (1667,1), (1669,1), (1693,1), (1697,1), (1699,1), (1709,1), (1721,1), (1723,1), (1733,1), (1741,1), (1747,1), (1753,1), (1759,1), (1777,1), (1783,1), (1787,1), (1789,1), (1801,1), (1811,1), (1823,1), (1831,1), (1847,1), (1861,1), (1867,1), (1871,1), (1873,1), (1877,1), (1879,1), (1889,1), (1901,1), (1907,1), (1913,1), (1931,1), (1933,1), (1949,1), (1951,1), (1973,1), (1979,1), (1987,1), (1993,1), (1997,1), (1999,1), (2003,1), (2011,1), (2017,1), (2027,1), (2029,1), (2039,1), (2053,1), (2063,1), (2069,1), (2081,1), (2083,1), (2087,1), (2089,1), (2099,1), (2111,1), (2113,1), (2129,1), (2131,1), (2137,1), (2141,1), (2143,1), (2153,1), (2161,1), (2179,1), (2203,1), (2207,1), (2213,1), (2221,1), (2237,1), (2239,1), (2243,1), (2251,1), (2267,1), (2269,1), (2273,1)]⟩
private def stats8 : PrimeProfile.Stats := ⟨579,488603,3233,462157⟩
private theorem check8 : profile8.checks stats8 := by decide +kernel

private def cell0 := stats0.plainCell (1/2) (223/128) 0 0 0
private theorem valid0 : cell0.valid := by decide +kernel
private theorem disc0 : floorValid (1/2) 0 0 := by decide +kernel

private def cell1 := stats0.plainCell (223/128) (85/32) (9147869/10000000) 0 1
private theorem valid1 : cell1.valid := by decide +kernel
private theorem disc1 : floorValid (223/128) 6 (9147869/10000000) := by decide +kernel

private def cell2 := stats0.plainCell (85/32) (411/128) (7345283/5000000) 1 1
private theorem valid2 : cell2.valid := by decide +kernel
private theorem disc2 : floorValid (85/32) 15 (7345283/5000000) := by decide +kernel

private def cell3 := stats0.plainCell (411/128) (225/64) (4194337/2500000) 1 1
private theorem valid3 : cell3.valid := by decide +kernel
private theorem disc3 : floorValid (411/128) 25 (4194337/2500000) := by decide +kernel

private def cell4 := stats1.plainCell (225/64) (239/64) (1774027/1000000) 1 1
private theorem valid4 : cell4.valid := by decide +kernel
private theorem disc4 : floorValid (225/64) 34 (1774027/1000000) := by decide +kernel

private def cell5 := stats1.plainCell (239/64) (499/128) (3658809/2000000) 1 1
private theorem valid5 : cell5.valid := by decide +kernel
private theorem disc5 : floorValid (239/64) 42 (3658809/2000000) := by decide +kernel

private def cell6 := stats2.plainCell (499/128) (515/128) (9346393/5000000) 1 2
private theorem valid6 : cell6.valid := by decide +kernel
private theorem disc6 : floorValid (499/128) 50 (9346393/5000000) := by decide +kernel

private def cell7 := stats3.plainCell (515/128) (527/128) (9463209/5000000) 2 2
private theorem valid7 : cell7.valid := by decide +kernel
private theorem disc7 : floorValid (515/128) 56 (9463209/5000000) := by decide +kernel

private def cell8 := stats4.plainCell (527/128) (537/128) (9560209/5000000) 2 2
private theorem valid8 : cell8.valid := by decide +kernel
private theorem disc8 : floorValid (527/128) 62 (9560209/5000000) := by decide +kernel

private def cell9 := stats4.plainCell (537/128) (17/4) (9629397/5000000) 2 2
private theorem valid9 : cell9.valid := by decide +kernel
private theorem disc9 : floorValid (537/128) 67 (9629397/5000000) := by decide +kernel

private def cell10 := stats5.plainCell 27 (4261/128) (10719997/5000000) 4 5
private theorem valid10 : cell10.valid := by decide +kernel
private theorem disc10 : floorValid 27 100000000 (10719997/5000000) := by decide +kernel

private def cell11 := stats6.plainCell (4261/128) (2639/64) (10719997/5000000) 5 5
private theorem valid11 : cell11.valid := by decide +kernel
private theorem disc11 : floorValid (4261/128) 100000000 (10719997/5000000) := by decide +kernel

private def cell12 := stats7.plainCell (2639/64) (7523/128) (10719997/5000000) 5 5
private theorem valid12 : cell12.valid := by decide +kernel
private theorem disc12 : floorValid (2639/64) 100000000 (10719997/5000000) := by decide +kernel

private def cell13 := stats8.plainCell (7523/128) 80 (10719997/5000000) 5 6
private theorem valid13 : cell13.valid := by decide +kernel
private theorem disc13 : floorValid (7523/128) 100000000 (10719997/5000000) := by decide +kernel

/-- Complete polynomial bounds in the low and high ranges covered by ordinary prime profiles alone. -/
theorem ordinary_cells {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 2 ≤ (minpoly ℤ z).natDegree) (hx : log (minpoly ℤ z).natDegree ≤ 17/4 ∨
      (27 ≤ log (minpoly ℤ z).natDegree ∧ log (minpoly ℤ z).natDegree ≤ 80)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let x := log (minpoly ℤ z).natDegree
  have hl : 1/2 ≤ x := by
    have h := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hd : (2:ℝ) ≤ (minpoly ℤ z).natDegree)
    dsimp [x]; linarith [log_two_gt_d9]
  change x ≤ 17/4 ∨ (27 ≤ x ∧ x ≤ 80) at hx
  rcases hx with hu | ⟨ha,hu⟩
  · have hleft := hl
    by_cases h0 : x ≤ (223/128)
    · apply PrimeProfile.Stats.plain_sound check0 valid0 disc0 hi hz hs hd
      exact ⟨by norm_num; linarith only [hleft],by norm_num; exact h0⟩
    by_cases h1 : x ≤ (85/32)
    · apply PrimeProfile.Stats.plain_sound check0 valid1 disc1 hi hz hs hd
      exact ⟨by norm_num; linarith only [h0],by norm_num; exact h1⟩
    by_cases h2 : x ≤ (411/128)
    · apply PrimeProfile.Stats.plain_sound check0 valid2 disc2 hi hz hs hd
      exact ⟨by norm_num; linarith only [h1],by norm_num; exact h2⟩
    by_cases h3 : x ≤ (225/64)
    · apply PrimeProfile.Stats.plain_sound check0 valid3 disc3 hi hz hs hd
      exact ⟨by norm_num; linarith only [h2],by norm_num; exact h3⟩
    by_cases h4 : x ≤ (239/64)
    · apply PrimeProfile.Stats.plain_sound check1 valid4 disc4 hi hz hs hd
      exact ⟨by norm_num; linarith only [h3],by norm_num; exact h4⟩
    by_cases h5 : x ≤ (499/128)
    · apply PrimeProfile.Stats.plain_sound check1 valid5 disc5 hi hz hs hd
      exact ⟨by norm_num; linarith only [h4],by norm_num; exact h5⟩
    by_cases h6 : x ≤ (515/128)
    · apply PrimeProfile.Stats.plain_sound check2 valid6 disc6 hi hz hs hd
      exact ⟨by norm_num; linarith only [h5],by norm_num; exact h6⟩
    by_cases h7 : x ≤ (527/128)
    · apply PrimeProfile.Stats.plain_sound check3 valid7 disc7 hi hz hs hd
      exact ⟨by norm_num; linarith only [h6],by norm_num; exact h7⟩
    by_cases h8 : x ≤ (537/128)
    · apply PrimeProfile.Stats.plain_sound check4 valid8 disc8 hi hz hs hd
      exact ⟨by norm_num; linarith only [h7],by norm_num; exact h8⟩
    apply PrimeProfile.Stats.plain_sound check4 valid9 disc9 hi hz hs hd
    exact ⟨by norm_num; linarith only [h8],by norm_num; exact hu⟩
  · have hleft := ha
    by_cases h10 : x ≤ (4261/128)
    · apply PrimeProfile.Stats.plain_sound check5 valid10 disc10 hi hz hs hd
      exact ⟨by norm_num; linarith only [hleft],by norm_num; exact h10⟩
    by_cases h11 : x ≤ (2639/64)
    · apply PrimeProfile.Stats.plain_sound check6 valid11 disc11 hi hz hs hd
      exact ⟨by norm_num; linarith only [h10],by norm_num; exact h11⟩
    by_cases h12 : x ≤ (7523/128)
    · apply PrimeProfile.Stats.plain_sound check7 valid12 disc12 hi hz hs hd
      exact ⟨by norm_num; linarith only [h11],by norm_num; exact h12⟩
    apply PrimeProfile.Stats.plain_sound check8 valid13 disc13 hi hz hs hd
    exact ⟨by norm_num; linarith only [h12],by norm_num; exact hu⟩

end Dobrowolski.Certificates
