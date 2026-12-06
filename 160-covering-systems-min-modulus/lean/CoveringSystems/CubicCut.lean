import CoveringSystems.MomentBand
import CoveringSystems.BandCounts

namespace CoveringSystems.R4
open DivisorModel

private theorem initial_count : PrimeCount.pi 100003=9593 := by
  rw [← PrimeCount.rank_correct (by decide)]; decide +kernel

private theorem moment00 (H : Nat) : (1024 : Rat)*((finiteStages 125003 H).map momentFactor).prod ≤ 5503369029333 :=
  moment_band (lo := 100003) (hi := 125003) (i := 9593) (j := 11735) (V := 5503369029333) (m := 134) (U := 4055902968440) H (by decide) (by decide) initial_count
    PrimeCount.count00 (by decide) (by decide +kernel) (by decide +kernel) ((certified_initial_moments H).2.2)

private theorem moment01 (H : Nat) : (1024 : Rat)*((finiteStages 156253 H).map momentFactor).prod ≤ 7446844511234 :=
  moment_band (lo := 125003) (hi := 156253) (i := 11735) (j := 14377) (V := 7446844511234) (m := 166) (U := 5503369029333) H (by decide) (by decide) PrimeCount.count00
    PrimeCount.count01 (by decide) (by decide +kernel) (by decide +kernel) (moment00 H)

private theorem moment02 (H : Nat) : (1024 : Rat)*((finiteStages 195316 H).map momentFactor).prod ≤ 9995463449928 :=
  moment_band (lo := 156253) (hi := 195316) (i := 14377) (j := 17601) (V := 9995463449928) (m := 202) (U := 7446844511234) H (by decide) (by decide) PrimeCount.count01
    PrimeCount.count02 (by decide) (by decide +kernel) (by decide +kernel) (moment01 H)

private theorem moment03 (H : Nat) : (1024 : Rat)*((finiteStages 244145 H).map momentFactor).prod ≤ 13345500728313 :=
  moment_band (lo := 195316) (hi := 244145) (i := 17601) (j := 21556) (V := 13345500728313) (m := 248) (U := 9995463449928) H (by decide) (by decide) PrimeCount.count02
    PrimeCount.count03 (by decide) (by decide +kernel) (by decide +kernel) (moment02 H)

private theorem moment04 (H : Nat) : (1024 : Rat)*((finiteStages 305181 H).map momentFactor).prod ≤ 17734706418712 :=
  moment_band (lo := 244145) (hi := 305181) (i := 21556) (j := 26424) (V := 17734706418712) (m := 305) (U := 13345500728313) H (by decide) (by decide) PrimeCount.count03
    PrimeCount.count04 (by decide) (by decide +kernel) (by decide +kernel) (moment03 H)

private theorem moment05 (H : Nat) : (1024 : Rat)*((finiteStages 381476 H).map momentFactor).prod ≤ 23456922166152 :=
  moment_band (lo := 305181) (hi := 381476) (i := 26424) (j := 32410) (V := 23456922166152) (m := 375) (U := 17734706418712) H (by decide) (by decide) PrimeCount.count04
    PrimeCount.count05 (by decide) (by decide +kernel) (by decide +kernel) (moment04 H)

private theorem moment06 (H : Nat) : (1024 : Rat)*((finiteStages 476845 H).map momentFactor).prod ≤ 30862532981618 :=
  moment_band (lo := 381476) (hi := 476845) (i := 32410) (j := 39768) (V := 30862532981618) (m := 460) (U := 23456922166152) H (by decide) (by decide) PrimeCount.count05
    PrimeCount.count06 (by decide) (by decide +kernel) (by decide +kernel) (moment05 H)

private theorem moment07 (H : Nat) : (1024 : Rat)*((finiteStages 596056 H).map momentFactor).prod ≤ 40411241548291 :=
  moment_band (lo := 476845) (hi := 596056) (i := 39768) (j := 48806) (V := 40411241548291) (m := 565) (U := 30862532981618) H (by decide) (by decide) PrimeCount.count06
    PrimeCount.count07 (by decide) (by decide +kernel) (by decide +kernel) (moment06 H)

private theorem moment08 (H : Nat) : (1024 : Rat)*((finiteStages 745070 H).map momentFactor).prod ≤ 52645135236575 :=
  moment_band (lo := 596056) (hi := 745070) (i := 48806) (j := 59883) (V := 52645135236575) (m := 693) (U := 40411241548291) H (by decide) (by decide) PrimeCount.count07
    PrimeCount.count08 (by decide) (by decide +kernel) (by decide +kernel) (moment07 H)

private theorem moment09 (H : Nat) : (1024 : Rat)*((finiteStages 931337 H).map momentFactor).prod ≤ 68366617269319 :=
  moment_band (lo := 745070) (hi := 931337) (i := 59883) (j := 73566) (V := 68366617269319) (m := 856) (U := 52645135236575) H (by decide) (by decide) PrimeCount.count08
    PrimeCount.count09 (by decide) (by decide +kernel) (by decide +kernel) (moment08 H)

private theorem moment10 (H : Nat) : (1024 : Rat)*((finiteStages 1164171 H).map momentFactor).prod ≤ 88346974218135 :=
  moment_band (lo := 931337) (hi := 1164171) (i := 73566) (j := 90351) (V := 88346974218135) (m := 1050) (U := 68366617269319) H (by decide) (by decide) PrimeCount.count09
    PrimeCount.count10 (by decide) (by decide +kernel) (by decide +kernel) (moment09 H)

private theorem moment11 (H : Nat) : (1024 : Rat)*((finiteStages 1455213 H).map momentFactor).prod ≤ 113706779908532 :=
  moment_band (lo := 1164171) (hi := 1455213) (i := 90351) (j := 111010) (V := 113706779908532) (m := 1292) (U := 88346974218135) H (by decide) (by decide) PrimeCount.count10
    PrimeCount.count11 (by decide) (by decide +kernel) (by decide +kernel) (moment10 H)

private theorem moment12 (H : Nat) : (1024 : Rat)*((finiteStages 1819016 H).map momentFactor).prod ≤ 145679293096648 :=
  moment_band (lo := 1455213) (hi := 1819016) (i := 111010) (j := 136384) (V := 145679293096648) (m := 1586) (U := 113706779908532) H (by decide) (by decide) PrimeCount.count11
    PrimeCount.count12 (by decide) (by decide +kernel) (by decide +kernel) (moment11 H)

private theorem moment13 (H : Nat) : (1024 : Rat)*((finiteStages 2273770 H).map momentFactor).prod ≤ 186137246833405 :=
  moment_band (lo := 1819016) (hi := 2273770) (i := 136384) (j := 167747) (V := 186137246833405) (m := 1961) (U := 145679293096648) H (by decide) (by decide) PrimeCount.count12
    PrimeCount.count13 (by decide) (by decide +kernel) (by decide +kernel) (moment12 H)

private theorem moment14 (H : Nat) : (1024 : Rat)*((finiteStages 2842212 H).map momentFactor).prod ≤ 236797217177841 :=
  moment_band (lo := 2273770) (hi := 2842212) (i := 167747) (j := 206261) (V := 236797217177841) (m := 2408) (U := 186137246833405) H (by decide) (by decide) PrimeCount.count13
    PrimeCount.count14 (by decide) (by decide +kernel) (by decide +kernel) (moment13 H)

private theorem moment15 (H : Nat) : (1024 : Rat)*((finiteStages 3552765 H).map momentFactor).prod ≤ 299985622572108 :=
  moment_band (lo := 2842212) (hi := 3552765) (i := 206261) (j := 253587) (V := 299985622572108) (m := 2958) (U := 236797217177841) H (by decide) (by decide) PrimeCount.count14
    PrimeCount.count15 (by decide) (by decide +kernel) (by decide +kernel) (moment14 H)

private theorem moment16 (H : Nat) : (1024 : Rat)*((finiteStages 4440956 H).map momentFactor).prod ≤ 378996225289409 :=
  moment_band (lo := 3552765) (hi := 4440956) (i := 253587) (j := 312061) (V := 378996225289409) (m := 3655) (U := 299985622572108) H (by decide) (by decide) PrimeCount.count15
    PrimeCount.count16 (by decide) (by decide +kernel) (by decide +kernel) (moment15 H)

private theorem moment17 (H : Nat) : (1024 : Rat)*((finiteStages 5551195 H).map momentFactor).prod ≤ 477123062147100 :=
  moment_band (lo := 4440956) (hi := 5551195) (i := 312061) (j := 384055) (V := 477123062147100) (m := 4500) (U := 378996225289409) H (by decide) (by decide) PrimeCount.count16
    PrimeCount.count17 (by decide) (by decide +kernel) (by decide +kernel) (moment16 H)

private theorem moment18 (H : Nat) : (1024 : Rat)*((finiteStages 6938993 H).map momentFactor).prod ≤ 598678470684889 :=
  moment_band (lo := 5551195) (hi := 6938993) (i := 384055) (j := 472772) (V := 598678470684889) (m := 5545) (U := 477123062147100) H (by decide) (by decide) PrimeCount.count17
    PrimeCount.count18 (by decide) (by decide +kernel) (by decide +kernel) (moment17 H)

private theorem moment19 (H : Nat) : (1024 : Rat)*((finiteStages 8673741 H).map momentFactor).prod ≤ 748747911040021 :=
  moment_band (lo := 6938993) (hi := 8673741) (i := 472772) (j := 582078) (V := 748747911040021) (m := 6832) (U := 598678470684889) H (by decide) (by decide) PrimeCount.count18
    PrimeCount.count19 (by decide) (by decide +kernel) (by decide +kernel) (moment18 H)

private theorem moment20 (H : Nat) : (1024 : Rat)*((finiteStages 10842176 H).map momentFactor).prod ≤ 933451406699762 :=
  moment_band (lo := 8673741) (hi := 10842176) (i := 582078) (j := 716773) (V := 933451406699762) (m := 8419) (U := 748747911040021) H (by decide) (by decide) PrimeCount.count19
    PrimeCount.count20 (by decide) (by decide +kernel) (by decide +kernel) (moment19 H)

private theorem moment21 (H : Nat) : (1024 : Rat)*((finiteStages 13552720 H).map momentFactor).prod ≤ 1160170264580754 :=
  moment_band (lo := 10842176) (hi := 13552720) (i := 716773) (j := 882823) (V := 1160170264580754) (m := 10379) (U := 933451406699762) H (by decide) (by decide) PrimeCount.count20
    PrimeCount.count21 (by decide) (by decide +kernel) (by decide +kernel) (moment20 H)

private theorem moment22 (H : Nat) : (1024 : Rat)*((finiteStages 16940900 H).map momentFactor).prod ≤ 1437879674990363 :=
  moment_band (lo := 13552720) (hi := 16940900) (i := 882823) (j := 1087708) (V := 1437879674990363) (m := 12806) (U := 1160170264580754) H (by decide) (by decide) PrimeCount.count21
    PrimeCount.count22 (by decide) (by decide +kernel) (by decide +kernel) (moment21 H)

private theorem moment23 (H : Nat) : (1024 : Rat)*((finiteStages 21176125 H).map momentFactor).prod ≤ 1776889052485526 :=
  moment_band (lo := 16940900) (hi := 21176125) (i := 1087708) (j := 1340380) (V := 1776889052485526) (m := 15792) (U := 1437879674990363) H (by decide) (by decide) PrimeCount.count22
    PrimeCount.count23 (by decide) (by decide +kernel) (by decide +kernel) (moment22 H)

private theorem moment24 (H : Nat) : (1024 : Rat)*((finiteStages 26470156 H).map momentFactor).prod ≤ 2189625443074760 :=
  moment_band (lo := 21176125) (hi := 26470156) (i := 1340380) (j := 1652028) (V := 2189625443074760) (m := 19478) (U := 1776889052485526) H (by decide) (by decide) PrimeCount.count23
    PrimeCount.count24 (by decide) (by decide +kernel) (by decide +kernel) (moment23 H)

private theorem moment25 (H : Nat) : (1024 : Rat)*((finiteStages 33087695 H).map momentFactor).prod ≤ 2691124606176188 :=
  moment_band (lo := 26470156) (hi := 33087695) (i := 1652028) (j := 2036685) (V := 2691124606176188) (m := 24042) (U := 2189625443074760) H (by decide) (by decide) PrimeCount.count24
    PrimeCount.count25 (by decide) (by decide +kernel) (by decide +kernel) (moment24 H)

private theorem moment26 (H : Nat) : (1024 : Rat)*((finiteStages 41359618 H).map momentFactor).prod ≤ 3298576510135756 :=
  moment_band (lo := 33087695) (hi := 41359618) (i := 2036685) (j := 2511269) (V := 3298576510135756) (m := 29662) (U := 2691124606176188) H (by decide) (by decide) PrimeCount.count25
    PrimeCount.count26 (by decide) (by decide +kernel) (by decide +kernel) (moment25 H)

private theorem moment27 (H : Nat) : (1024 : Rat)*((finiteStages 51699522 H).map momentFactor).prod ≤ 4032494480197148 :=
  moment_band (lo := 41359618) (hi := 51699522) (i := 2511269) (j := 3096859) (V := 4032494480197148) (m := 36600) (U := 3298576510135756) H (by decide) (by decide) PrimeCount.count26
    PrimeCount.count27 (by decide) (by decide +kernel) (by decide +kernel) (moment26 H)

private theorem moment28 (H : Nat) : (1024 : Rat)*((finiteStages 64624402 H).map momentFactor).prod ≤ 4917262389169141 :=
  moment_band (lo := 51699522) (hi := 64624402) (i := 3096859) (j := 3819701) (V := 4917262389169141) (m := 45178) (U := 4032494480197148) H (by decide) (by decide) PrimeCount.count27
    PrimeCount.count28 (by decide) (by decide +kernel) (by decide +kernel) (moment27 H)

private theorem moment29 (H : Nat) : (1024 : Rat)*((finiteStages 80780502 H).map momentFactor).prod ≤ 5981668631232863 :=
  moment_band (lo := 64624402) (hi := 80780502) (i := 3819701) (j := 4712297) (V := 5981668631232863) (m := 55788) (U := 4917262389169141) H (by decide) (by decide) PrimeCount.count28
    PrimeCount.count29 (by decide) (by decide +kernel) (by decide +kernel) (moment28 H)

private theorem moment30 (H : Nat) : (1024 : Rat)*((finiteStages 100975627 H).map momentFactor).prod ≤ 7258872268559819 :=
  moment_band (lo := 80780502) (hi := 100975627) (i := 4712297) (j := 5814344) (V := 7258872268559819) (m := 68878) (U := 5981668631232863) H (by decide) (by decide) PrimeCount.count29
    PrimeCount.count30 (by decide) (by decide +kernel) (by decide +kernel) (moment29 H)

private theorem moment31 (H : Nat) : (1024 : Rat)*((finiteStages 126219533 H).map momentFactor).prod ≤ 8788559883795061 :=
  moment_band (lo := 100975627) (hi := 126219533) (i := 5814344) (j := 7175625) (V := 8788559883795061) (m := 85081) (U := 7258872268559819) H (by decide) (by decide) PrimeCount.count30
    PrimeCount.count31 (by decide) (by decide +kernel) (by decide +kernel) (moment30 H)

private theorem moment32 (H : Nat) : (1024 : Rat)*((finiteStages 157774416 H).map momentFactor).prod ≤ 10615877708908474 :=
  moment_band (lo := 126219533) (hi := 157774416) (i := 7175625) (j := 8856656) (V := 10615877708908474) (m := 105065) (U := 8788559883795061) H (by decide) (by decide) PrimeCount.count31
    PrimeCount.count32 (by decide) (by decide +kernel) (by decide +kernel) (moment31 H)

private theorem moment33 (H : Nat) : (1024 : Rat)*((finiteStages 197218020 H).map momentFactor).prod ≤ 12794792058889779 :=
  moment_band (lo := 157774416) (hi := 197218020) (i := 8856656) (j := 10933482) (V := 12794792058889779) (m := 129802) (U := 10615877708908474) H (by decide) (by decide) PrimeCount.count32
    PrimeCount.count33 (by decide) (by decide +kernel) (by decide +kernel) (moment32 H)

private theorem moment34 (H : Nat) : (1024 : Rat)*((finiteStages 246522525 H).map momentFactor).prod ≤ 15387353369448642 :=
  moment_band (lo := 197218020) (hi := 246522525) (i := 10933482) (j := 13499380) (V := 15387353369448642) (m := 160369) (U := 12794792058889779) H (by decide) (by decide) PrimeCount.count33
    PrimeCount.count34 (by decide) (by decide +kernel) (by decide +kernel) (moment33 H)

private theorem moment35 (H : Nat) : (1024 : Rat)*((finiteStages 300000000 H).map momentFactor).prod ≤ 18025420544893502 :=
  moment_band (lo := 246522525) (hi := 300000000) (i := 13499380) (j := 16252325) (V := 18025420544893502) (m := 172060) (U := 15387353369448642) H (by decide) (by decide) PrimeCount.count34
    PrimeCount.count_at_cutoff (by decide) (by decide +kernel) (by decide +kernel) (moment34 H)

theorem cutoff_third_moment (H : Nat) :
    (1024 : Rat)*((finiteStages 300000000 H).map momentFactor).prod ≤ 18025420544893502 := moment35 H

/-- Uniform in the integer period, with elementary prime counting and verified block moments. -/
theorem numerical_remainder (H : Nat) : remainder 300000000 H * 2^54 ≤ 522263362896 := by
  have hh := cutoff_third_moment H
  let z := ((finiteStages 300000000 H).map momentFactor).prod
  have he : remainder 300000000 H * (Tail.chargeScale*(16252325 : Rat)^2)=z := by
    unfold remainder; rw [PrimeCount.finiteStage_count_at_cutoff H]
    exact Rat.div_mul_cancel (by decide +kernel)
  have hc : (Tail.chargeScale*(16252325 : Rat)^2)*1024*522263362896 ≥ (2^54 : Rat)*18025420544893502 := by decide +kernel
  have hpos : 0 < (Tail.chargeScale*(16252325 : Rat)^2)*1024 := by decide +kernel
  apply Rat.le_of_mul_le_mul_right (c := (Tail.chargeScale*(16252325 : Rat)^2)*1024) _ hpos
  change 1024*z ≤ _ at hh
  have hmul := Rat.mul_le_mul_of_nonneg_left hh (by decide +kernel : (0 : Rat) ≤ 2^54)
  grind only

private theorem scale_obstruction {x r : Rat} (h : 1 ≤ x+r) (hr : r*2^54 ≤ 522263362896) :
    2^54 ≤ x*2^54+522263362896 := by
  have hh := Rat.mul_le_mul_of_nonneg_right h (by decide +kernel : (0 : Rat) ≤ 2^54)
  grind only

theorem finite_numerical_obstruction {S : List (Nat × Int)} (hm : ∀ p ∈ S, 1 < p.1)
    (hd : (S.map Prod.fst).Nodup) (hc : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ n-p.2)
    (hk : ∀ p ∈ S, 13225 ≤ p.1) {H : Nat} (hH : period S ≤ H) (hl : 300000000 ≤ H) :
    2^54 ≤ jointCost 13225 (finiteStages 300000000 H) [1]*2^54+522263362896 :=
  scale_obstruction (x := jointCost 13225 (finiteStages 300000000 H) [1]) (r := remainder 300000000 H)
    (finite_obstruction (H := H) hm hd hc hk hH hl) (numerical_remainder H)

end CoveringSystems.R4
