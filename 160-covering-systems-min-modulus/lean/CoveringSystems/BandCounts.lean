import CoveringSystems.BandCounts.G00
import CoveringSystems.BandCounts.G01
import CoveringSystems.BandCounts.G02
import CoveringSystems.BandCounts.G03
import CoveringSystems.BandCounts.G04
import CoveringSystems.BandCounts.G05
import CoveringSystems.BandCounts.G06
import CoveringSystems.BandCounts.G07
import CoveringSystems.BandCounts.G08
import CoveringSystems.BandCounts.G09
import CoveringSystems.BandCounts.G10
import CoveringSystems.BandCounts.G11
import CoveringSystems.BandCounts.G12
import CoveringSystems.BandCounts.G13
import CoveringSystems.BandCounts.G14
import CoveringSystems.BandCounts.G15
import CoveringSystems.BandCounts.G16
import CoveringSystems.BandCounts.G17
import CoveringSystems.BandCounts.G18
import CoveringSystems.BandCounts.G19
import CoveringSystems.BandCounts.G20
import CoveringSystems.BandCounts.G21
import CoveringSystems.BandCounts.G22
import CoveringSystems.BandCounts.G23
import CoveringSystems.CutoffCount

namespace CoveringSystems.PrimeCount

private theorem count_by_strikes {n k r z result : Nat} (hs : k ≤ 100003) (hp : 0 < k)
    (hl : k ≤ n) (hu : n < (k+1)^2) (hr : rank k=r) (hc : strikeBlock n 1 k n=z)
    (hend : z+r=1+result) : pi n=result := by
  have he := strike_correct n 0 k (by omega)
  rw [phi_zero] at he
  simp only [Nat.zero_add] at he
  have h := phi_square hl hp hu
  rw [← rank_correct hs,hr,← he,hc] at h; omega

private theorem all00 : strikeBlock 125003 1 353 125003=11665 := by
  rw [show 353=128+225 by decide,strike_append,piece00_000]
  rw [show 225=128+97 by decide,strike_append,piece00_001]
  exact piece00_002
theorem count00 : pi 125003=11735 := count_by_strikes (k := 353) (r := 71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all00 (by decide)

private theorem all01 : strikeBlock 156253 1 395 156253=14301 := by
  rw [show 395=128+267 by decide,strike_append,piece01_000]
  rw [show 267=128+139 by decide,strike_append,piece01_001]
  rw [show 139=128+11 by decide,strike_append,piece01_002]
  exact piece01_003
theorem count01 : pi 156253=14377 := count_by_strikes (k := 395) (r := 77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all01 (by decide)

private theorem all02 : strikeBlock 195316 1 441 195316=17517 := by
  rw [show 441=128+313 by decide,strike_append,piece02_000]
  rw [show 313=128+185 by decide,strike_append,piece02_001]
  rw [show 185=128+57 by decide,strike_append,piece02_002]
  exact piece02_003
theorem count02 : pi 195316=17601 := count_by_strikes (k := 441) (r := 85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all02 (by decide)

private theorem all03 : strikeBlock 244145 1 494 244145=21463 := by
  rw [show 494=128+366 by decide,strike_append,piece03_000]
  rw [show 366=128+238 by decide,strike_append,piece03_001]
  rw [show 238=128+110 by decide,strike_append,piece03_002]
  exact piece03_003
theorem count03 : pi 244145=21556 := count_by_strikes (k := 494) (r := 94) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all03 (by decide)

private theorem all04 : strikeBlock 305181 1 552 305181=26324 := by
  rw [show 552=128+424 by decide,strike_append,piece04_000]
  rw [show 424=128+296 by decide,strike_append,piece04_001]
  rw [show 296=128+168 by decide,strike_append,piece04_002]
  rw [show 168=128+40 by decide,strike_append,piece04_003]
  exact piece04_004
theorem count04 : pi 305181=26424 := count_by_strikes (k := 552) (r := 101) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all04 (by decide)

private theorem all05 : strikeBlock 381476 1 617 381476=32298 := by
  rw [show 617=128+489 by decide,strike_append,piece05_000]
  rw [show 489=128+361 by decide,strike_append,piece05_001]
  rw [show 361=128+233 by decide,strike_append,piece05_002]
  rw [show 233=128+105 by decide,strike_append,piece05_003]
  exact piece05_004
theorem count05 : pi 381476=32410 := count_by_strikes (k := 617) (r := 113) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all05 (by decide)

private theorem all06 : strikeBlock 476845 1 690 476845=39645 := by
  rw [show 690=128+562 by decide,strike_append,piece06_000]
  rw [show 562=128+434 by decide,strike_append,piece06_001]
  rw [show 434=128+306 by decide,strike_append,piece06_002]
  rw [show 306=128+178 by decide,strike_append,piece06_003]
  rw [show 178=128+50 by decide,strike_append,piece06_004]
  exact piece06_005
theorem count06 : pi 476845=39768 := count_by_strikes (k := 690) (r := 124) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all06 (by decide)

private theorem all07 : strikeBlock 596056 1 772 596056=48671 := by
  rw [show 772=128+644 by decide,strike_append,piece07_000]
  rw [show 644=128+516 by decide,strike_append,piece07_001]
  rw [show 516=128+388 by decide,strike_append,piece07_002]
  rw [show 388=128+260 by decide,strike_append,piece07_003]
  rw [show 260=128+132 by decide,strike_append,piece07_004]
  rw [show 132=128+4 by decide,strike_append,piece07_005]
  exact piece07_006
theorem count07 : pi 596056=48806 := count_by_strikes (k := 772) (r := 136) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all07 (by decide)

private theorem all08 : strikeBlock 745070 1 863 745070=59734 := by
  rw [show 863=128+735 by decide,strike_append,piece08_000]
  rw [show 735=128+607 by decide,strike_append,piece08_001]
  rw [show 607=128+479 by decide,strike_append,piece08_002]
  rw [show 479=128+351 by decide,strike_append,piece08_003]
  rw [show 351=128+223 by decide,strike_append,piece08_004]
  rw [show 223=128+95 by decide,strike_append,piece08_005]
  exact piece08_006
theorem count08 : pi 745070=59883 := count_by_strikes (k := 863) (r := 150) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all08 (by decide)

private theorem all09 : strikeBlock 931337 1 965 931337=73405 := by
  rw [show 965=128+837 by decide,strike_append,piece09_000]
  rw [show 837=128+709 by decide,strike_append,piece09_001]
  rw [show 709=128+581 by decide,strike_append,piece09_002]
  rw [show 581=128+453 by decide,strike_append,piece09_003]
  rw [show 453=128+325 by decide,strike_append,piece09_004]
  rw [show 325=128+197 by decide,strike_append,piece09_005]
  rw [show 197=128+69 by decide,strike_append,piece09_006]
  exact piece09_007
theorem count09 : pi 931337=73566 := count_by_strikes (k := 965) (r := 162) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all09 (by decide)

private theorem all10 : strikeBlock 1164171 1 1078 1164171=90172 := by
  rw [show 1078=128+950 by decide,strike_append,piece10_000]
  rw [show 950=128+822 by decide,strike_append,piece10_001]
  rw [show 822=128+694 by decide,strike_append,piece10_002]
  rw [show 694=128+566 by decide,strike_append,piece10_003]
  rw [show 566=128+438 by decide,strike_append,piece10_004]
  rw [show 438=128+310 by decide,strike_append,piece10_005]
  rw [show 310=128+182 by decide,strike_append,piece10_006]
  rw [show 182=128+54 by decide,strike_append,piece10_007]
  exact piece10_008
theorem count10 : pi 1164171=90351 := count_by_strikes (k := 1078) (r := 180) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all10 (by decide)

private theorem all11 : strikeBlock 1455213 1 1206 1455213=110814 := by
  rw [show 1206=128+1078 by decide,strike_append,piece11_000]
  rw [show 1078=128+950 by decide,strike_append,piece11_001]
  rw [show 950=128+822 by decide,strike_append,piece11_002]
  rw [show 822=128+694 by decide,strike_append,piece11_003]
  rw [show 694=128+566 by decide,strike_append,piece11_004]
  rw [show 566=128+438 by decide,strike_append,piece11_005]
  rw [show 438=128+310 by decide,strike_append,piece11_006]
  rw [show 310=128+182 by decide,strike_append,piece11_007]
  rw [show 182=128+54 by decide,strike_append,piece11_008]
  exact piece11_009
theorem count11 : pi 1455213=111010 := count_by_strikes (k := 1206) (r := 197) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all11 (by decide)

private theorem all12 : strikeBlock 1819016 1 1348 1819016=136168 := by
  rw [show 1348=128+1220 by decide,strike_append,piece12_000]
  rw [show 1220=128+1092 by decide,strike_append,piece12_001]
  rw [show 1092=128+964 by decide,strike_append,piece12_002]
  rw [show 964=128+836 by decide,strike_append,piece12_003]
  rw [show 836=128+708 by decide,strike_append,piece12_004]
  rw [show 708=128+580 by decide,strike_append,piece12_005]
  rw [show 580=128+452 by decide,strike_append,piece12_006]
  rw [show 452=128+324 by decide,strike_append,piece12_007]
  rw [show 324=128+196 by decide,strike_append,piece12_008]
  rw [show 196=128+68 by decide,strike_append,piece12_009]
  exact piece12_010
theorem count12 : pi 1819016=136384 := count_by_strikes (k := 1348) (r := 217) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all12 (by decide)

private theorem all13 : strikeBlock 2273770 1 1507 2273770=167509 := by
  rw [show 1507=128+1379 by decide,strike_append,piece13_000]
  rw [show 1379=128+1251 by decide,strike_append,piece13_001]
  rw [show 1251=128+1123 by decide,strike_append,piece13_002]
  rw [show 1123=128+995 by decide,strike_append,piece13_003]
  rw [show 995=128+867 by decide,strike_append,piece13_004]
  rw [show 867=128+739 by decide,strike_append,piece13_005]
  rw [show 739=128+611 by decide,strike_append,piece13_006]
  rw [show 611=128+483 by decide,strike_append,piece13_007]
  rw [show 483=128+355 by decide,strike_append,piece13_008]
  rw [show 355=128+227 by decide,strike_append,piece13_009]
  rw [show 227=128+99 by decide,strike_append,piece13_010]
  exact piece13_011
theorem count13 : pi 2273770=167747 := count_by_strikes (k := 1507) (r := 239) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all13 (by decide)

private theorem all14 : strikeBlock 2842212 1 1685 2842212=205999 := by
  rw [show 1685=128+1557 by decide,strike_append,piece14_000]
  rw [show 1557=128+1429 by decide,strike_append,piece14_001]
  rw [show 1429=128+1301 by decide,strike_append,piece14_002]
  rw [show 1301=128+1173 by decide,strike_append,piece14_003]
  rw [show 1173=128+1045 by decide,strike_append,piece14_004]
  rw [show 1045=128+917 by decide,strike_append,piece14_005]
  rw [show 917=128+789 by decide,strike_append,piece14_006]
  rw [show 789=128+661 by decide,strike_append,piece14_007]
  rw [show 661=128+533 by decide,strike_append,piece14_008]
  rw [show 533=128+405 by decide,strike_append,piece14_009]
  rw [show 405=128+277 by decide,strike_append,piece14_010]
  rw [show 277=128+149 by decide,strike_append,piece14_011]
  rw [show 149=128+21 by decide,strike_append,piece14_012]
  exact piece14_013
theorem count14 : pi 2842212=206261 := count_by_strikes (k := 1685) (r := 263) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all14 (by decide)

private theorem all15 : strikeBlock 3552765 1 1884 3552765=253299 := by
  rw [show 1884=128+1756 by decide,strike_append,piece15_000]
  rw [show 1756=128+1628 by decide,strike_append,piece15_001]
  rw [show 1628=128+1500 by decide,strike_append,piece15_002]
  rw [show 1500=128+1372 by decide,strike_append,piece15_003]
  rw [show 1372=128+1244 by decide,strike_append,piece15_004]
  rw [show 1244=128+1116 by decide,strike_append,piece15_005]
  rw [show 1116=128+988 by decide,strike_append,piece15_006]
  rw [show 988=128+860 by decide,strike_append,piece15_007]
  rw [show 860=128+732 by decide,strike_append,piece15_008]
  rw [show 732=128+604 by decide,strike_append,piece15_009]
  rw [show 604=128+476 by decide,strike_append,piece15_010]
  rw [show 476=128+348 by decide,strike_append,piece15_011]
  rw [show 348=128+220 by decide,strike_append,piece15_012]
  rw [show 220=128+92 by decide,strike_append,piece15_013]
  exact piece15_014
theorem count15 : pi 3552765=253587 := count_by_strikes (k := 1884) (r := 289) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all15 (by decide)

private theorem all16 : strikeBlock 4440956 1 2107 4440956=311745 := by
  rw [show 2107=128+1979 by decide,strike_append,piece16_000]
  rw [show 1979=128+1851 by decide,strike_append,piece16_001]
  rw [show 1851=128+1723 by decide,strike_append,piece16_002]
  rw [show 1723=128+1595 by decide,strike_append,piece16_003]
  rw [show 1595=128+1467 by decide,strike_append,piece16_004]
  rw [show 1467=128+1339 by decide,strike_append,piece16_005]
  rw [show 1339=128+1211 by decide,strike_append,piece16_006]
  rw [show 1211=128+1083 by decide,strike_append,piece16_007]
  rw [show 1083=128+955 by decide,strike_append,piece16_008]
  rw [show 955=128+827 by decide,strike_append,piece16_009]
  rw [show 827=128+699 by decide,strike_append,piece16_010]
  rw [show 699=128+571 by decide,strike_append,piece16_011]
  rw [show 571=128+443 by decide,strike_append,piece16_012]
  rw [show 443=128+315 by decide,strike_append,piece16_013]
  rw [show 315=128+187 by decide,strike_append,piece16_014]
  rw [show 187=128+59 by decide,strike_append,piece16_015]
  exact piece16_016
theorem count16 : pi 4440956=312061 := count_by_strikes (k := 2107) (r := 317) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all16 (by decide)

private theorem all17 : strikeBlock 5551195 1 2356 5551195=383707 := by
  rw [show 2356=128+2228 by decide,strike_append,piece17_000]
  rw [show 2228=128+2100 by decide,strike_append,piece17_001]
  rw [show 2100=128+1972 by decide,strike_append,piece17_002]
  rw [show 1972=128+1844 by decide,strike_append,piece17_003]
  rw [show 1844=128+1716 by decide,strike_append,piece17_004]
  rw [show 1716=128+1588 by decide,strike_append,piece17_005]
  rw [show 1588=128+1460 by decide,strike_append,piece17_006]
  rw [show 1460=128+1332 by decide,strike_append,piece17_007]
  rw [show 1332=128+1204 by decide,strike_append,piece17_008]
  rw [show 1204=128+1076 by decide,strike_append,piece17_009]
  rw [show 1076=128+948 by decide,strike_append,piece17_010]
  rw [show 948=128+820 by decide,strike_append,piece17_011]
  rw [show 820=128+692 by decide,strike_append,piece17_012]
  rw [show 692=128+564 by decide,strike_append,piece17_013]
  rw [show 564=128+436 by decide,strike_append,piece17_014]
  rw [show 436=128+308 by decide,strike_append,piece17_015]
  rw [show 308=128+180 by decide,strike_append,piece17_016]
  rw [show 180=128+52 by decide,strike_append,piece17_017]
  exact piece17_018
theorem count17 : pi 5551195=384055 := count_by_strikes (k := 2356) (r := 349) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all17 (by decide)

private theorem all18 : strikeBlock 6938993 1 2634 6938993=472391 := by
  rw [show 2634=128+2506 by decide,strike_append,piece18_000]
  rw [show 2506=128+2378 by decide,strike_append,piece18_001]
  rw [show 2378=128+2250 by decide,strike_append,piece18_002]
  rw [show 2250=128+2122 by decide,strike_append,piece18_003]
  rw [show 2122=128+1994 by decide,strike_append,piece18_004]
  rw [show 1994=128+1866 by decide,strike_append,piece18_005]
  rw [show 1866=128+1738 by decide,strike_append,piece18_006]
  rw [show 1738=128+1610 by decide,strike_append,piece18_007]
  rw [show 1610=128+1482 by decide,strike_append,piece18_008]
  rw [show 1482=128+1354 by decide,strike_append,piece18_009]
  rw [show 1354=128+1226 by decide,strike_append,piece18_010]
  rw [show 1226=128+1098 by decide,strike_append,piece18_011]
  rw [show 1098=128+970 by decide,strike_append,piece18_012]
  rw [show 970=128+842 by decide,strike_append,piece18_013]
  rw [show 842=128+714 by decide,strike_append,piece18_014]
  rw [show 714=128+586 by decide,strike_append,piece18_015]
  rw [show 586=128+458 by decide,strike_append,piece18_016]
  rw [show 458=128+330 by decide,strike_append,piece18_017]
  rw [show 330=128+202 by decide,strike_append,piece18_018]
  rw [show 202=128+74 by decide,strike_append,piece18_019]
  exact piece18_020
theorem count18 : pi 6938993=472772 := count_by_strikes (k := 2634) (r := 382) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all18 (by decide)

private theorem all19 : strikeBlock 8673741 1 2945 8673741=581655 := by
  rw [show 2945=128+2817 by decide,strike_append,piece19_000]
  rw [show 2817=128+2689 by decide,strike_append,piece19_001]
  rw [show 2689=128+2561 by decide,strike_append,piece19_002]
  rw [show 2561=128+2433 by decide,strike_append,piece19_003]
  rw [show 2433=128+2305 by decide,strike_append,piece19_004]
  rw [show 2305=128+2177 by decide,strike_append,piece19_005]
  rw [show 2177=128+2049 by decide,strike_append,piece19_006]
  rw [show 2049=128+1921 by decide,strike_append,piece19_007]
  rw [show 1921=128+1793 by decide,strike_append,piece19_008]
  rw [show 1793=128+1665 by decide,strike_append,piece19_009]
  rw [show 1665=128+1537 by decide,strike_append,piece19_010]
  rw [show 1537=128+1409 by decide,strike_append,piece19_011]
  rw [show 1409=128+1281 by decide,strike_append,piece19_012]
  rw [show 1281=128+1153 by decide,strike_append,piece19_013]
  rw [show 1153=128+1025 by decide,strike_append,piece19_014]
  rw [show 1025=128+897 by decide,strike_append,piece19_015]
  rw [show 897=128+769 by decide,strike_append,piece19_016]
  rw [show 769=128+641 by decide,strike_append,piece19_017]
  rw [show 641=128+513 by decide,strike_append,piece19_018]
  rw [show 513=128+385 by decide,strike_append,piece19_019]
  rw [show 385=128+257 by decide,strike_append,piece19_020]
  rw [show 257=128+129 by decide,strike_append,piece19_021]
  rw [show 129=128+1 by decide,strike_append,piece19_022]
  exact piece19_023
theorem count19 : pi 8673741=582078 := count_by_strikes (k := 2945) (r := 424) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all19 (by decide)

private theorem all20 : strikeBlock 10842176 1 3292 10842176=716312 := by
  rw [show 3292=128+3164 by decide,strike_append,piece20_000]
  rw [show 3164=128+3036 by decide,strike_append,piece20_001]
  rw [show 3036=128+2908 by decide,strike_append,piece20_002]
  rw [show 2908=128+2780 by decide,strike_append,piece20_003]
  rw [show 2780=128+2652 by decide,strike_append,piece20_004]
  rw [show 2652=128+2524 by decide,strike_append,piece20_005]
  rw [show 2524=128+2396 by decide,strike_append,piece20_006]
  rw [show 2396=128+2268 by decide,strike_append,piece20_007]
  rw [show 2268=128+2140 by decide,strike_append,piece20_008]
  rw [show 2140=128+2012 by decide,strike_append,piece20_009]
  rw [show 2012=128+1884 by decide,strike_append,piece20_010]
  rw [show 1884=128+1756 by decide,strike_append,piece20_011]
  rw [show 1756=128+1628 by decide,strike_append,piece20_012]
  rw [show 1628=128+1500 by decide,strike_append,piece20_013]
  rw [show 1500=128+1372 by decide,strike_append,piece20_014]
  rw [show 1372=128+1244 by decide,strike_append,piece20_015]
  rw [show 1244=128+1116 by decide,strike_append,piece20_016]
  rw [show 1116=128+988 by decide,strike_append,piece20_017]
  rw [show 988=128+860 by decide,strike_append,piece20_018]
  rw [show 860=128+732 by decide,strike_append,piece20_019]
  rw [show 732=128+604 by decide,strike_append,piece20_020]
  rw [show 604=128+476 by decide,strike_append,piece20_021]
  rw [show 476=128+348 by decide,strike_append,piece20_022]
  rw [show 348=128+220 by decide,strike_append,piece20_023]
  exact piece20_024
theorem count20 : pi 10842176=716773 := count_by_strikes (k := 3292) (r := 462) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all20 (by decide)

private theorem all21 : strikeBlock 13552720 1 3681 13552720=882310 := by
  rw [show 3681=128+3553 by decide,strike_append,piece21_000]
  rw [show 3553=128+3425 by decide,strike_append,piece21_001]
  rw [show 3425=128+3297 by decide,strike_append,piece21_002]
  rw [show 3297=128+3169 by decide,strike_append,piece21_003]
  rw [show 3169=128+3041 by decide,strike_append,piece21_004]
  rw [show 3041=128+2913 by decide,strike_append,piece21_005]
  rw [show 2913=128+2785 by decide,strike_append,piece21_006]
  rw [show 2785=128+2657 by decide,strike_append,piece21_007]
  rw [show 2657=128+2529 by decide,strike_append,piece21_008]
  rw [show 2529=128+2401 by decide,strike_append,piece21_009]
  rw [show 2401=128+2273 by decide,strike_append,piece21_010]
  rw [show 2273=128+2145 by decide,strike_append,piece21_011]
  rw [show 2145=128+2017 by decide,strike_append,piece21_012]
  rw [show 2017=128+1889 by decide,strike_append,piece21_013]
  rw [show 1889=128+1761 by decide,strike_append,piece21_014]
  rw [show 1761=128+1633 by decide,strike_append,piece21_015]
  rw [show 1633=128+1505 by decide,strike_append,piece21_016]
  rw [show 1505=128+1377 by decide,strike_append,piece21_017]
  rw [show 1377=128+1249 by decide,strike_append,piece21_018]
  rw [show 1249=128+1121 by decide,strike_append,piece21_019]
  rw [show 1121=128+993 by decide,strike_append,piece21_020]
  rw [show 993=128+865 by decide,strike_append,piece21_021]
  rw [show 865=128+737 by decide,strike_append,piece21_022]
  rw [show 737=128+609 by decide,strike_append,piece21_023]
  exact piece21_024
theorem count21 : pi 13552720=882823 := count_by_strikes (k := 3681) (r := 514) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all21 (by decide)

private theorem all22 : strikeBlock 16940900 1 4115 16940900=1087143 := by
  rw [show 4115=128+3987 by decide,strike_append,piece22_000]
  rw [show 3987=128+3859 by decide,strike_append,piece22_001]
  rw [show 3859=128+3731 by decide,strike_append,piece22_002]
  rw [show 3731=128+3603 by decide,strike_append,piece22_003]
  rw [show 3603=128+3475 by decide,strike_append,piece22_004]
  rw [show 3475=128+3347 by decide,strike_append,piece22_005]
  rw [show 3347=128+3219 by decide,strike_append,piece22_006]
  rw [show 3219=128+3091 by decide,strike_append,piece22_007]
  rw [show 3091=128+2963 by decide,strike_append,piece22_008]
  rw [show 2963=128+2835 by decide,strike_append,piece22_009]
  rw [show 2835=128+2707 by decide,strike_append,piece22_010]
  rw [show 2707=128+2579 by decide,strike_append,piece22_011]
  rw [show 2579=128+2451 by decide,strike_append,piece22_012]
  rw [show 2451=128+2323 by decide,strike_append,piece22_013]
  rw [show 2323=128+2195 by decide,strike_append,piece22_014]
  rw [show 2195=128+2067 by decide,strike_append,piece22_015]
  rw [show 2067=128+1939 by decide,strike_append,piece22_016]
  rw [show 1939=128+1811 by decide,strike_append,piece22_017]
  rw [show 1811=128+1683 by decide,strike_append,piece22_018]
  rw [show 1683=128+1555 by decide,strike_append,piece22_019]
  rw [show 1555=128+1427 by decide,strike_append,piece22_020]
  rw [show 1427=128+1299 by decide,strike_append,piece22_021]
  rw [show 1299=128+1171 by decide,strike_append,piece22_022]
  rw [show 1171=128+1043 by decide,strike_append,piece22_023]
  rw [show 1043=1024+19 by decide,strike_append,piece22_024]
  exact piece22_025
theorem count22 : pi 16940900=1087708 := count_by_strikes (k := 4115) (r := 566) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all22 (by decide)

private theorem all23 : strikeBlock 21176125 1 4601 21176125=1339759 := by
  rw [show 4601=128+4473 by decide,strike_append,piece23_000]
  rw [show 4473=128+4345 by decide,strike_append,piece23_001]
  rw [show 4345=128+4217 by decide,strike_append,piece23_002]
  rw [show 4217=128+4089 by decide,strike_append,piece23_003]
  rw [show 4089=128+3961 by decide,strike_append,piece23_004]
  rw [show 3961=128+3833 by decide,strike_append,piece23_005]
  rw [show 3833=128+3705 by decide,strike_append,piece23_006]
  rw [show 3705=128+3577 by decide,strike_append,piece23_007]
  rw [show 3577=128+3449 by decide,strike_append,piece23_008]
  rw [show 3449=128+3321 by decide,strike_append,piece23_009]
  rw [show 3321=128+3193 by decide,strike_append,piece23_010]
  rw [show 3193=128+3065 by decide,strike_append,piece23_011]
  rw [show 3065=128+2937 by decide,strike_append,piece23_012]
  rw [show 2937=128+2809 by decide,strike_append,piece23_013]
  rw [show 2809=128+2681 by decide,strike_append,piece23_014]
  rw [show 2681=128+2553 by decide,strike_append,piece23_015]
  rw [show 2553=128+2425 by decide,strike_append,piece23_016]
  rw [show 2425=128+2297 by decide,strike_append,piece23_017]
  rw [show 2297=128+2169 by decide,strike_append,piece23_018]
  rw [show 2169=128+2041 by decide,strike_append,piece23_019]
  rw [show 2041=128+1913 by decide,strike_append,piece23_020]
  rw [show 1913=128+1785 by decide,strike_append,piece23_021]
  rw [show 1785=128+1657 by decide,strike_append,piece23_022]
  rw [show 1657=128+1529 by decide,strike_append,piece23_023]
  rw [show 1529=1024+505 by decide,strike_append,piece23_024]
  exact piece23_025
theorem count23 : pi 21176125=1340380 := count_by_strikes (k := 4601) (r := 622) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all23 (by decide)

private theorem all24 : strikeBlock 26470156 1 5144 26470156=1651344 := by
  rw [show 5144=128+5016 by decide,strike_append,piece24_000]
  rw [show 5016=128+4888 by decide,strike_append,piece24_001]
  rw [show 4888=128+4760 by decide,strike_append,piece24_002]
  rw [show 4760=128+4632 by decide,strike_append,piece24_003]
  rw [show 4632=128+4504 by decide,strike_append,piece24_004]
  rw [show 4504=128+4376 by decide,strike_append,piece24_005]
  rw [show 4376=128+4248 by decide,strike_append,piece24_006]
  rw [show 4248=128+4120 by decide,strike_append,piece24_007]
  rw [show 4120=128+3992 by decide,strike_append,piece24_008]
  rw [show 3992=128+3864 by decide,strike_append,piece24_009]
  rw [show 3864=128+3736 by decide,strike_append,piece24_010]
  rw [show 3736=128+3608 by decide,strike_append,piece24_011]
  rw [show 3608=128+3480 by decide,strike_append,piece24_012]
  rw [show 3480=128+3352 by decide,strike_append,piece24_013]
  rw [show 3352=128+3224 by decide,strike_append,piece24_014]
  rw [show 3224=128+3096 by decide,strike_append,piece24_015]
  rw [show 3096=128+2968 by decide,strike_append,piece24_016]
  rw [show 2968=128+2840 by decide,strike_append,piece24_017]
  rw [show 2840=128+2712 by decide,strike_append,piece24_018]
  rw [show 2712=128+2584 by decide,strike_append,piece24_019]
  rw [show 2584=128+2456 by decide,strike_append,piece24_020]
  rw [show 2456=128+2328 by decide,strike_append,piece24_021]
  rw [show 2328=128+2200 by decide,strike_append,piece24_022]
  rw [show 2200=128+2072 by decide,strike_append,piece24_023]
  rw [show 2072=1024+1048 by decide,strike_append,piece24_024]
  rw [show 1048=1024+24 by decide,strike_append,piece24_025]
  exact piece24_026
theorem count24 : pi 26470156=1652028 := count_by_strikes (k := 5144) (r := 685) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all24 (by decide)

private theorem all25 : strikeBlock 33087695 1 5752 33087695=2035929 := by
  rw [show 5752=128+5624 by decide,strike_append,piece25_000]
  rw [show 5624=128+5496 by decide,strike_append,piece25_001]
  rw [show 5496=128+5368 by decide,strike_append,piece25_002]
  rw [show 5368=128+5240 by decide,strike_append,piece25_003]
  rw [show 5240=128+5112 by decide,strike_append,piece25_004]
  rw [show 5112=128+4984 by decide,strike_append,piece25_005]
  rw [show 4984=128+4856 by decide,strike_append,piece25_006]
  rw [show 4856=128+4728 by decide,strike_append,piece25_007]
  rw [show 4728=128+4600 by decide,strike_append,piece25_008]
  rw [show 4600=128+4472 by decide,strike_append,piece25_009]
  rw [show 4472=128+4344 by decide,strike_append,piece25_010]
  rw [show 4344=128+4216 by decide,strike_append,piece25_011]
  rw [show 4216=128+4088 by decide,strike_append,piece25_012]
  rw [show 4088=128+3960 by decide,strike_append,piece25_013]
  rw [show 3960=128+3832 by decide,strike_append,piece25_014]
  rw [show 3832=128+3704 by decide,strike_append,piece25_015]
  rw [show 3704=128+3576 by decide,strike_append,piece25_016]
  rw [show 3576=128+3448 by decide,strike_append,piece25_017]
  rw [show 3448=128+3320 by decide,strike_append,piece25_018]
  rw [show 3320=128+3192 by decide,strike_append,piece25_019]
  rw [show 3192=128+3064 by decide,strike_append,piece25_020]
  rw [show 3064=128+2936 by decide,strike_append,piece25_021]
  rw [show 2936=128+2808 by decide,strike_append,piece25_022]
  rw [show 2808=128+2680 by decide,strike_append,piece25_023]
  rw [show 2680=1024+1656 by decide,strike_append,piece25_024]
  rw [show 1656=1024+632 by decide,strike_append,piece25_025]
  exact piece25_026
theorem count25 : pi 33087695=2036685 := count_by_strikes (k := 5752) (r := 757) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all25 (by decide)

private theorem all26 : strikeBlock 41359618 1 6431 41359618=2510434 := by
  rw [show 6431=128+6303 by decide,strike_append,piece26_000]
  rw [show 6303=128+6175 by decide,strike_append,piece26_001]
  rw [show 6175=128+6047 by decide,strike_append,piece26_002]
  rw [show 6047=128+5919 by decide,strike_append,piece26_003]
  rw [show 5919=128+5791 by decide,strike_append,piece26_004]
  rw [show 5791=128+5663 by decide,strike_append,piece26_005]
  rw [show 5663=128+5535 by decide,strike_append,piece26_006]
  rw [show 5535=128+5407 by decide,strike_append,piece26_007]
  rw [show 5407=128+5279 by decide,strike_append,piece26_008]
  rw [show 5279=128+5151 by decide,strike_append,piece26_009]
  rw [show 5151=128+5023 by decide,strike_append,piece26_010]
  rw [show 5023=128+4895 by decide,strike_append,piece26_011]
  rw [show 4895=128+4767 by decide,strike_append,piece26_012]
  rw [show 4767=128+4639 by decide,strike_append,piece26_013]
  rw [show 4639=128+4511 by decide,strike_append,piece26_014]
  rw [show 4511=128+4383 by decide,strike_append,piece26_015]
  rw [show 4383=128+4255 by decide,strike_append,piece26_016]
  rw [show 4255=128+4127 by decide,strike_append,piece26_017]
  rw [show 4127=128+3999 by decide,strike_append,piece26_018]
  rw [show 3999=128+3871 by decide,strike_append,piece26_019]
  rw [show 3871=128+3743 by decide,strike_append,piece26_020]
  rw [show 3743=128+3615 by decide,strike_append,piece26_021]
  rw [show 3615=128+3487 by decide,strike_append,piece26_022]
  rw [show 3487=128+3359 by decide,strike_append,piece26_023]
  rw [show 3359=1024+2335 by decide,strike_append,piece26_024]
  rw [show 2335=1024+1311 by decide,strike_append,piece26_025]
  rw [show 1311=1024+287 by decide,strike_append,piece26_026]
  exact piece26_027
theorem count26 : pi 41359618=2511269 := count_by_strikes (k := 6431) (r := 836) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all26 (by decide)

private theorem all27 : strikeBlock 51699522 1 7190 51699522=3095942 := by
  rw [show 7190=128+7062 by decide,strike_append,piece27_000]
  rw [show 7062=128+6934 by decide,strike_append,piece27_001]
  rw [show 6934=128+6806 by decide,strike_append,piece27_002]
  rw [show 6806=128+6678 by decide,strike_append,piece27_003]
  rw [show 6678=128+6550 by decide,strike_append,piece27_004]
  rw [show 6550=128+6422 by decide,strike_append,piece27_005]
  rw [show 6422=128+6294 by decide,strike_append,piece27_006]
  rw [show 6294=128+6166 by decide,strike_append,piece27_007]
  rw [show 6166=128+6038 by decide,strike_append,piece27_008]
  rw [show 6038=128+5910 by decide,strike_append,piece27_009]
  rw [show 5910=128+5782 by decide,strike_append,piece27_010]
  rw [show 5782=128+5654 by decide,strike_append,piece27_011]
  rw [show 5654=128+5526 by decide,strike_append,piece27_012]
  rw [show 5526=128+5398 by decide,strike_append,piece27_013]
  rw [show 5398=128+5270 by decide,strike_append,piece27_014]
  rw [show 5270=128+5142 by decide,strike_append,piece27_015]
  rw [show 5142=128+5014 by decide,strike_append,piece27_016]
  rw [show 5014=128+4886 by decide,strike_append,piece27_017]
  rw [show 4886=128+4758 by decide,strike_append,piece27_018]
  rw [show 4758=128+4630 by decide,strike_append,piece27_019]
  rw [show 4630=128+4502 by decide,strike_append,piece27_020]
  rw [show 4502=128+4374 by decide,strike_append,piece27_021]
  rw [show 4374=128+4246 by decide,strike_append,piece27_022]
  rw [show 4246=128+4118 by decide,strike_append,piece27_023]
  rw [show 4118=1024+3094 by decide,strike_append,piece27_024]
  rw [show 3094=1024+2070 by decide,strike_append,piece27_025]
  rw [show 2070=1024+1046 by decide,strike_append,piece27_026]
  rw [show 1046=1024+22 by decide,strike_append,piece27_027]
  exact piece27_028
theorem count27 : pi 51699522=3096859 := count_by_strikes (k := 7190) (r := 918) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all27 (by decide)

private theorem all28 : strikeBlock 64624402 1 8038 64624402=3818692 := by
  rw [show 8038=128+7910 by decide,strike_append,piece28_000]
  rw [show 7910=128+7782 by decide,strike_append,piece28_001]
  rw [show 7782=128+7654 by decide,strike_append,piece28_002]
  rw [show 7654=128+7526 by decide,strike_append,piece28_003]
  rw [show 7526=128+7398 by decide,strike_append,piece28_004]
  rw [show 7398=128+7270 by decide,strike_append,piece28_005]
  rw [show 7270=128+7142 by decide,strike_append,piece28_006]
  rw [show 7142=128+7014 by decide,strike_append,piece28_007]
  rw [show 7014=128+6886 by decide,strike_append,piece28_008]
  rw [show 6886=128+6758 by decide,strike_append,piece28_009]
  rw [show 6758=128+6630 by decide,strike_append,piece28_010]
  rw [show 6630=128+6502 by decide,strike_append,piece28_011]
  rw [show 6502=128+6374 by decide,strike_append,piece28_012]
  rw [show 6374=128+6246 by decide,strike_append,piece28_013]
  rw [show 6246=128+6118 by decide,strike_append,piece28_014]
  rw [show 6118=128+5990 by decide,strike_append,piece28_015]
  rw [show 5990=128+5862 by decide,strike_append,piece28_016]
  rw [show 5862=128+5734 by decide,strike_append,piece28_017]
  rw [show 5734=128+5606 by decide,strike_append,piece28_018]
  rw [show 5606=128+5478 by decide,strike_append,piece28_019]
  rw [show 5478=128+5350 by decide,strike_append,piece28_020]
  rw [show 5350=128+5222 by decide,strike_append,piece28_021]
  rw [show 5222=128+5094 by decide,strike_append,piece28_022]
  rw [show 5094=128+4966 by decide,strike_append,piece28_023]
  rw [show 4966=1024+3942 by decide,strike_append,piece28_024]
  rw [show 3942=1024+2918 by decide,strike_append,piece28_025]
  rw [show 2918=1024+1894 by decide,strike_append,piece28_026]
  rw [show 1894=1024+870 by decide,strike_append,piece28_027]
  exact piece28_028
theorem count28 : pi 64624402=3819701 := count_by_strikes (k := 8038) (r := 1010) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all28 (by decide)

private theorem all29 : strikeBlock 80780502 1 8987 80780502=4711182 := by
  rw [show 8987=128+8859 by decide,strike_append,piece29_000]
  rw [show 8859=128+8731 by decide,strike_append,piece29_001]
  rw [show 8731=128+8603 by decide,strike_append,piece29_002]
  rw [show 8603=128+8475 by decide,strike_append,piece29_003]
  rw [show 8475=128+8347 by decide,strike_append,piece29_004]
  rw [show 8347=128+8219 by decide,strike_append,piece29_005]
  rw [show 8219=128+8091 by decide,strike_append,piece29_006]
  rw [show 8091=128+7963 by decide,strike_append,piece29_007]
  rw [show 7963=128+7835 by decide,strike_append,piece29_008]
  rw [show 7835=128+7707 by decide,strike_append,piece29_009]
  rw [show 7707=128+7579 by decide,strike_append,piece29_010]
  rw [show 7579=128+7451 by decide,strike_append,piece29_011]
  rw [show 7451=128+7323 by decide,strike_append,piece29_012]
  rw [show 7323=128+7195 by decide,strike_append,piece29_013]
  rw [show 7195=128+7067 by decide,strike_append,piece29_014]
  rw [show 7067=128+6939 by decide,strike_append,piece29_015]
  rw [show 6939=128+6811 by decide,strike_append,piece29_016]
  rw [show 6811=128+6683 by decide,strike_append,piece29_017]
  rw [show 6683=128+6555 by decide,strike_append,piece29_018]
  rw [show 6555=128+6427 by decide,strike_append,piece29_019]
  rw [show 6427=128+6299 by decide,strike_append,piece29_020]
  rw [show 6299=128+6171 by decide,strike_append,piece29_021]
  rw [show 6171=128+6043 by decide,strike_append,piece29_022]
  rw [show 6043=128+5915 by decide,strike_append,piece29_023]
  rw [show 5915=1024+4891 by decide,strike_append,piece29_024]
  rw [show 4891=1024+3867 by decide,strike_append,piece29_025]
  rw [show 3867=1024+2843 by decide,strike_append,piece29_026]
  rw [show 2843=1024+1819 by decide,strike_append,piece29_027]
  rw [show 1819=1024+795 by decide,strike_append,piece29_028]
  exact piece29_029
theorem count29 : pi 80780502=4712297 := count_by_strikes (k := 8987) (r := 1116) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all29 (by decide)

private theorem all30 : strikeBlock 100975627 1 10048 100975627=5813112 := by
  rw [show 10048=128+9920 by decide,strike_append,piece30_000]
  rw [show 9920=128+9792 by decide,strike_append,piece30_001]
  rw [show 9792=128+9664 by decide,strike_append,piece30_002]
  rw [show 9664=128+9536 by decide,strike_append,piece30_003]
  rw [show 9536=128+9408 by decide,strike_append,piece30_004]
  rw [show 9408=128+9280 by decide,strike_append,piece30_005]
  rw [show 9280=128+9152 by decide,strike_append,piece30_006]
  rw [show 9152=128+9024 by decide,strike_append,piece30_007]
  rw [show 9024=128+8896 by decide,strike_append,piece30_008]
  rw [show 8896=128+8768 by decide,strike_append,piece30_009]
  rw [show 8768=128+8640 by decide,strike_append,piece30_010]
  rw [show 8640=128+8512 by decide,strike_append,piece30_011]
  rw [show 8512=128+8384 by decide,strike_append,piece30_012]
  rw [show 8384=128+8256 by decide,strike_append,piece30_013]
  rw [show 8256=128+8128 by decide,strike_append,piece30_014]
  rw [show 8128=128+8000 by decide,strike_append,piece30_015]
  rw [show 8000=128+7872 by decide,strike_append,piece30_016]
  rw [show 7872=128+7744 by decide,strike_append,piece30_017]
  rw [show 7744=128+7616 by decide,strike_append,piece30_018]
  rw [show 7616=128+7488 by decide,strike_append,piece30_019]
  rw [show 7488=128+7360 by decide,strike_append,piece30_020]
  rw [show 7360=128+7232 by decide,strike_append,piece30_021]
  rw [show 7232=128+7104 by decide,strike_append,piece30_022]
  rw [show 7104=128+6976 by decide,strike_append,piece30_023]
  rw [show 6976=1024+5952 by decide,strike_append,piece30_024]
  rw [show 5952=1024+4928 by decide,strike_append,piece30_025]
  rw [show 4928=1024+3904 by decide,strike_append,piece30_026]
  rw [show 3904=1024+2880 by decide,strike_append,piece30_027]
  rw [show 2880=1024+1856 by decide,strike_append,piece30_028]
  rw [show 1856=1024+832 by decide,strike_append,piece30_029]
  exact piece30_030
theorem count30 : pi 100975627=5814344 := count_by_strikes (k := 10048) (r := 1233) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all30 (by decide)

private theorem all31 : strikeBlock 126219533 1 11234 126219533=7174269 := by
  rw [show 11234=128+11106 by decide,strike_append,piece31_000]
  rw [show 11106=128+10978 by decide,strike_append,piece31_001]
  rw [show 10978=128+10850 by decide,strike_append,piece31_002]
  rw [show 10850=128+10722 by decide,strike_append,piece31_003]
  rw [show 10722=128+10594 by decide,strike_append,piece31_004]
  rw [show 10594=128+10466 by decide,strike_append,piece31_005]
  rw [show 10466=128+10338 by decide,strike_append,piece31_006]
  rw [show 10338=128+10210 by decide,strike_append,piece31_007]
  rw [show 10210=128+10082 by decide,strike_append,piece31_008]
  rw [show 10082=128+9954 by decide,strike_append,piece31_009]
  rw [show 9954=128+9826 by decide,strike_append,piece31_010]
  rw [show 9826=128+9698 by decide,strike_append,piece31_011]
  rw [show 9698=128+9570 by decide,strike_append,piece31_012]
  rw [show 9570=128+9442 by decide,strike_append,piece31_013]
  rw [show 9442=128+9314 by decide,strike_append,piece31_014]
  rw [show 9314=128+9186 by decide,strike_append,piece31_015]
  rw [show 9186=128+9058 by decide,strike_append,piece31_016]
  rw [show 9058=128+8930 by decide,strike_append,piece31_017]
  rw [show 8930=128+8802 by decide,strike_append,piece31_018]
  rw [show 8802=128+8674 by decide,strike_append,piece31_019]
  rw [show 8674=128+8546 by decide,strike_append,piece31_020]
  rw [show 8546=128+8418 by decide,strike_append,piece31_021]
  rw [show 8418=128+8290 by decide,strike_append,piece31_022]
  rw [show 8290=128+8162 by decide,strike_append,piece31_023]
  rw [show 8162=1024+7138 by decide,strike_append,piece31_024]
  rw [show 7138=1024+6114 by decide,strike_append,piece31_025]
  rw [show 6114=1024+5090 by decide,strike_append,piece31_026]
  rw [show 5090=1024+4066 by decide,strike_append,piece31_027]
  rw [show 4066=1024+3042 by decide,strike_append,piece31_028]
  rw [show 3042=1024+2018 by decide,strike_append,piece31_029]
  rw [show 2018=1024+994 by decide,strike_append,piece31_030]
  exact piece31_031
theorem count31 : pi 126219533=7175625 := count_by_strikes (k := 11234) (r := 1357) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all31 (by decide)

private theorem all32 : strikeBlock 157774416 1 12560 157774416=8855157 := by
  rw [show 12560=128+12432 by decide,strike_append,piece32_000]
  rw [show 12432=128+12304 by decide,strike_append,piece32_001]
  rw [show 12304=128+12176 by decide,strike_append,piece32_002]
  rw [show 12176=128+12048 by decide,strike_append,piece32_003]
  rw [show 12048=128+11920 by decide,strike_append,piece32_004]
  rw [show 11920=128+11792 by decide,strike_append,piece32_005]
  rw [show 11792=128+11664 by decide,strike_append,piece32_006]
  rw [show 11664=128+11536 by decide,strike_append,piece32_007]
  rw [show 11536=128+11408 by decide,strike_append,piece32_008]
  rw [show 11408=128+11280 by decide,strike_append,piece32_009]
  rw [show 11280=128+11152 by decide,strike_append,piece32_010]
  rw [show 11152=128+11024 by decide,strike_append,piece32_011]
  rw [show 11024=128+10896 by decide,strike_append,piece32_012]
  rw [show 10896=128+10768 by decide,strike_append,piece32_013]
  rw [show 10768=128+10640 by decide,strike_append,piece32_014]
  rw [show 10640=128+10512 by decide,strike_append,piece32_015]
  rw [show 10512=128+10384 by decide,strike_append,piece32_016]
  rw [show 10384=128+10256 by decide,strike_append,piece32_017]
  rw [show 10256=128+10128 by decide,strike_append,piece32_018]
  rw [show 10128=128+10000 by decide,strike_append,piece32_019]
  rw [show 10000=128+9872 by decide,strike_append,piece32_020]
  rw [show 9872=128+9744 by decide,strike_append,piece32_021]
  rw [show 9744=128+9616 by decide,strike_append,piece32_022]
  rw [show 9616=128+9488 by decide,strike_append,piece32_023]
  rw [show 9488=1024+8464 by decide,strike_append,piece32_024]
  rw [show 8464=1024+7440 by decide,strike_append,piece32_025]
  rw [show 7440=1024+6416 by decide,strike_append,piece32_026]
  rw [show 6416=1024+5392 by decide,strike_append,piece32_027]
  rw [show 5392=1024+4368 by decide,strike_append,piece32_028]
  rw [show 4368=1024+3344 by decide,strike_append,piece32_029]
  rw [show 3344=1024+2320 by decide,strike_append,piece32_030]
  rw [show 2320=1024+1296 by decide,strike_append,piece32_031]
  rw [show 1296=1024+272 by decide,strike_append,piece32_032]
  exact piece32_033
theorem count32 : pi 157774416=8856656 := count_by_strikes (k := 12560) (r := 1500) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all32 (by decide)

private theorem all33 : strikeBlock 197218020 1 14043 197218020=10931827 := by
  rw [show 14043=128+13915 by decide,strike_append,piece33_000]
  rw [show 13915=128+13787 by decide,strike_append,piece33_001]
  rw [show 13787=128+13659 by decide,strike_append,piece33_002]
  rw [show 13659=128+13531 by decide,strike_append,piece33_003]
  rw [show 13531=128+13403 by decide,strike_append,piece33_004]
  rw [show 13403=128+13275 by decide,strike_append,piece33_005]
  rw [show 13275=128+13147 by decide,strike_append,piece33_006]
  rw [show 13147=128+13019 by decide,strike_append,piece33_007]
  rw [show 13019=128+12891 by decide,strike_append,piece33_008]
  rw [show 12891=128+12763 by decide,strike_append,piece33_009]
  rw [show 12763=128+12635 by decide,strike_append,piece33_010]
  rw [show 12635=128+12507 by decide,strike_append,piece33_011]
  rw [show 12507=128+12379 by decide,strike_append,piece33_012]
  rw [show 12379=128+12251 by decide,strike_append,piece33_013]
  rw [show 12251=128+12123 by decide,strike_append,piece33_014]
  rw [show 12123=128+11995 by decide,strike_append,piece33_015]
  rw [show 11995=128+11867 by decide,strike_append,piece33_016]
  rw [show 11867=128+11739 by decide,strike_append,piece33_017]
  rw [show 11739=128+11611 by decide,strike_append,piece33_018]
  rw [show 11611=128+11483 by decide,strike_append,piece33_019]
  rw [show 11483=128+11355 by decide,strike_append,piece33_020]
  rw [show 11355=128+11227 by decide,strike_append,piece33_021]
  rw [show 11227=128+11099 by decide,strike_append,piece33_022]
  rw [show 11099=128+10971 by decide,strike_append,piece33_023]
  rw [show 10971=1024+9947 by decide,strike_append,piece33_024]
  rw [show 9947=1024+8923 by decide,strike_append,piece33_025]
  rw [show 8923=1024+7899 by decide,strike_append,piece33_026]
  rw [show 7899=1024+6875 by decide,strike_append,piece33_027]
  rw [show 6875=1024+5851 by decide,strike_append,piece33_028]
  rw [show 5851=1024+4827 by decide,strike_append,piece33_029]
  rw [show 4827=1024+3803 by decide,strike_append,piece33_030]
  rw [show 3803=1024+2779 by decide,strike_append,piece33_031]
  rw [show 2779=1024+1755 by decide,strike_append,piece33_032]
  rw [show 1755=1024+731 by decide,strike_append,piece33_033]
  exact piece33_034
theorem count33 : pi 197218020=10933482 := count_by_strikes (k := 14043) (r := 1656) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all33 (by decide)

private theorem all34 : strikeBlock 246522525 1 15701 246522525=13497550 := by
  rw [show 15701=128+15573 by decide,strike_append,piece34_000]
  rw [show 15573=128+15445 by decide,strike_append,piece34_001]
  rw [show 15445=128+15317 by decide,strike_append,piece34_002]
  rw [show 15317=128+15189 by decide,strike_append,piece34_003]
  rw [show 15189=128+15061 by decide,strike_append,piece34_004]
  rw [show 15061=128+14933 by decide,strike_append,piece34_005]
  rw [show 14933=128+14805 by decide,strike_append,piece34_006]
  rw [show 14805=128+14677 by decide,strike_append,piece34_007]
  rw [show 14677=128+14549 by decide,strike_append,piece34_008]
  rw [show 14549=128+14421 by decide,strike_append,piece34_009]
  rw [show 14421=128+14293 by decide,strike_append,piece34_010]
  rw [show 14293=128+14165 by decide,strike_append,piece34_011]
  rw [show 14165=128+14037 by decide,strike_append,piece34_012]
  rw [show 14037=128+13909 by decide,strike_append,piece34_013]
  rw [show 13909=128+13781 by decide,strike_append,piece34_014]
  rw [show 13781=128+13653 by decide,strike_append,piece34_015]
  rw [show 13653=128+13525 by decide,strike_append,piece34_016]
  rw [show 13525=128+13397 by decide,strike_append,piece34_017]
  rw [show 13397=128+13269 by decide,strike_append,piece34_018]
  rw [show 13269=128+13141 by decide,strike_append,piece34_019]
  rw [show 13141=128+13013 by decide,strike_append,piece34_020]
  rw [show 13013=128+12885 by decide,strike_append,piece34_021]
  rw [show 12885=128+12757 by decide,strike_append,piece34_022]
  rw [show 12757=128+12629 by decide,strike_append,piece34_023]
  rw [show 12629=1024+11605 by decide,strike_append,piece34_024]
  rw [show 11605=1024+10581 by decide,strike_append,piece34_025]
  rw [show 10581=1024+9557 by decide,strike_append,piece34_026]
  rw [show 9557=1024+8533 by decide,strike_append,piece34_027]
  rw [show 8533=1024+7509 by decide,strike_append,piece34_028]
  rw [show 7509=1024+6485 by decide,strike_append,piece34_029]
  rw [show 6485=1024+5461 by decide,strike_append,piece34_030]
  rw [show 5461=1024+4437 by decide,strike_append,piece34_031]
  rw [show 4437=1024+3413 by decide,strike_append,piece34_032]
  rw [show 3413=1024+2389 by decide,strike_append,piece34_033]
  rw [show 2389=1024+1365 by decide,strike_append,piece34_034]
  rw [show 1365=1024+341 by decide,strike_append,piece34_035]
  exact piece34_036
theorem count34 : pi 246522525=13499380 := count_by_strikes (k := 15701) (r := 1831) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all34 (by decide)

end CoveringSystems.PrimeCount
