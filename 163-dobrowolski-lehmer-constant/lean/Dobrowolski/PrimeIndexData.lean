import Dobrowolski.PrimeIndexScan

namespace Dobrowolski.PrimeCounting

open Finset

private theorem join_scan (k l r a b c : ℕ) (hr : l+2^k=r)
    (h₁ : indexScan k l a=some b) (h₂ : indexScan k r b=some c) :
    indexScan (k+1) l a=some c := by rw [indexScan,hr,h₁]; exact h₂

private theorem scan12_0 : indexScan 12 0 0 = some 564 :=
  by decide +kernel

private theorem scan12_4096 : indexScan 12 4096 564 = some 1028 :=
  by decide +kernel

private theorem scan12_8192 : indexScan 12 8192 1028 = some 1469 :=
  by decide +kernel

private theorem scan12_12288 : indexScan 12 12288 1469 = some 1900 :=
  by decide +kernel

private theorem scan12_16384 : indexScan 12 16384 1900 = some 2312 :=
  by decide +kernel

private theorem scan12_20480 : indexScan 12 20480 2312 = some 2725 :=
  by decide +kernel

private theorem scan12_24576 : indexScan 12 24576 2725 = some 3124 :=
  by decide +kernel

private theorem scan12_28672 : indexScan 12 28672 3124 = some 3512 :=
  by decide +kernel

private theorem scan12_32768 : indexScan 12 32768 3512 = some 3908 :=
  by decide +kernel

private theorem scan12_36864 : indexScan 12 36864 3908 = some 4288 :=
  by decide +kernel

private theorem scan12_40960 : indexScan 12 40960 4288 = some 4678 :=
  by decide +kernel

private theorem scan12_45056 : indexScan 12 45056 4678 = some 5051 :=
  by decide +kernel

private theorem scan12_49152 : indexScan 12 49152 5051 = some 5432 :=
  by decide +kernel

private theorem scan12_53248 : indexScan 12 53248 5432 = some 5814 :=
  by decide +kernel

private theorem scan12_57344 : indexScan 12 57344 5814 = some 6179 :=
  by decide +kernel

private theorem scan12_61440 : indexScan 12 61440 6179 = some 6542 :=
  by decide +kernel

private theorem scan12_65536 : indexScan 12 65536 6542 = some 6906 :=
  by decide +kernel

private theorem scan12_69632 : indexScan 12 69632 6906 = some 7281 :=
  by decide +kernel

private theorem scan12_73728 : indexScan 12 73728 7281 = some 7649 :=
  by decide +kernel

private theorem scan12_77824 : indexScan 12 77824 7649 = some 8009 :=
  by decide +kernel

private theorem scan12_81920 : indexScan 12 81920 8009 = some 8363 :=
  by decide +kernel

private theorem scan12_86016 : indexScan 12 86016 8363 = some 8727 :=
  by decide +kernel

private theorem scan12_90112 : indexScan 12 90112 8727 = some 9087 :=
  by decide +kernel

private theorem scan12_94208 : indexScan 12 94208 9087 = some 9439 :=
  by decide +kernel

private theorem scan12_98304 : indexScan 12 98304 9439 = some 9592 :=
  by decide +kernel

private theorem scan12_102400 : indexScan 12 102400 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_106496 : indexScan 12 106496 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_110592 : indexScan 12 110592 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_114688 : indexScan 12 114688 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_118784 : indexScan 12 118784 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_122880 : indexScan 12 122880 9592 = some 9592 :=
  by decide +kernel

private theorem scan12_126976 : indexScan 12 126976 9592 = some 9592 :=
  by decide +kernel

private theorem scan13_0 : indexScan 13 0 0 = some 1028 :=
  join_scan 12 0 4096 0 564 1028 rfl scan12_0 scan12_4096

private theorem scan13_8192 : indexScan 13 8192 1028 = some 1900 :=
  join_scan 12 8192 12288 1028 1469 1900 rfl scan12_8192 scan12_12288

private theorem scan13_16384 : indexScan 13 16384 1900 = some 2725 :=
  join_scan 12 16384 20480 1900 2312 2725 rfl scan12_16384 scan12_20480

private theorem scan13_24576 : indexScan 13 24576 2725 = some 3512 :=
  join_scan 12 24576 28672 2725 3124 3512 rfl scan12_24576 scan12_28672

private theorem scan13_32768 : indexScan 13 32768 3512 = some 4288 :=
  join_scan 12 32768 36864 3512 3908 4288 rfl scan12_32768 scan12_36864

private theorem scan13_40960 : indexScan 13 40960 4288 = some 5051 :=
  join_scan 12 40960 45056 4288 4678 5051 rfl scan12_40960 scan12_45056

private theorem scan13_49152 : indexScan 13 49152 5051 = some 5814 :=
  join_scan 12 49152 53248 5051 5432 5814 rfl scan12_49152 scan12_53248

private theorem scan13_57344 : indexScan 13 57344 5814 = some 6542 :=
  join_scan 12 57344 61440 5814 6179 6542 rfl scan12_57344 scan12_61440

private theorem scan13_65536 : indexScan 13 65536 6542 = some 7281 :=
  join_scan 12 65536 69632 6542 6906 7281 rfl scan12_65536 scan12_69632

private theorem scan13_73728 : indexScan 13 73728 7281 = some 8009 :=
  join_scan 12 73728 77824 7281 7649 8009 rfl scan12_73728 scan12_77824

private theorem scan13_81920 : indexScan 13 81920 8009 = some 8727 :=
  join_scan 12 81920 86016 8009 8363 8727 rfl scan12_81920 scan12_86016

private theorem scan13_90112 : indexScan 13 90112 8727 = some 9439 :=
  join_scan 12 90112 94208 8727 9087 9439 rfl scan12_90112 scan12_94208

private theorem scan13_98304 : indexScan 13 98304 9439 = some 9592 :=
  join_scan 12 98304 102400 9439 9592 9592 rfl scan12_98304 scan12_102400

private theorem scan13_106496 : indexScan 13 106496 9592 = some 9592 :=
  join_scan 12 106496 110592 9592 9592 9592 rfl scan12_106496 scan12_110592

private theorem scan13_114688 : indexScan 13 114688 9592 = some 9592 :=
  join_scan 12 114688 118784 9592 9592 9592 rfl scan12_114688 scan12_118784

private theorem scan13_122880 : indexScan 13 122880 9592 = some 9592 :=
  join_scan 12 122880 126976 9592 9592 9592 rfl scan12_122880 scan12_126976

private theorem scan14_0 : indexScan 14 0 0 = some 1900 :=
  join_scan 13 0 8192 0 1028 1900 rfl scan13_0 scan13_8192

private theorem scan14_16384 : indexScan 14 16384 1900 = some 3512 :=
  join_scan 13 16384 24576 1900 2725 3512 rfl scan13_16384 scan13_24576

private theorem scan14_32768 : indexScan 14 32768 3512 = some 5051 :=
  join_scan 13 32768 40960 3512 4288 5051 rfl scan13_32768 scan13_40960

private theorem scan14_49152 : indexScan 14 49152 5051 = some 6542 :=
  join_scan 13 49152 57344 5051 5814 6542 rfl scan13_49152 scan13_57344

private theorem scan14_65536 : indexScan 14 65536 6542 = some 8009 :=
  join_scan 13 65536 73728 6542 7281 8009 rfl scan13_65536 scan13_73728

private theorem scan14_81920 : indexScan 14 81920 8009 = some 9439 :=
  join_scan 13 81920 90112 8009 8727 9439 rfl scan13_81920 scan13_90112

private theorem scan14_98304 : indexScan 14 98304 9439 = some 9592 :=
  join_scan 13 98304 106496 9439 9592 9592 rfl scan13_98304 scan13_106496

private theorem scan14_114688 : indexScan 14 114688 9592 = some 9592 :=
  join_scan 13 114688 122880 9592 9592 9592 rfl scan13_114688 scan13_122880

private theorem scan15_0 : indexScan 15 0 0 = some 3512 :=
  join_scan 14 0 16384 0 1900 3512 rfl scan14_0 scan14_16384

private theorem scan15_32768 : indexScan 15 32768 3512 = some 6542 :=
  join_scan 14 32768 49152 3512 5051 6542 rfl scan14_32768 scan14_49152

private theorem scan15_65536 : indexScan 15 65536 6542 = some 9439 :=
  join_scan 14 65536 81920 6542 8009 9439 rfl scan14_65536 scan14_81920

private theorem scan15_98304 : indexScan 15 98304 9439 = some 9592 :=
  join_scan 14 98304 114688 9439 9592 9592 rfl scan14_98304 scan14_114688

private theorem scan16_0 : indexScan 16 0 0 = some 6542 :=
  join_scan 15 0 32768 0 3512 6542 rfl scan15_0 scan15_32768

private theorem scan16_65536 : indexScan 16 65536 6542 = some 9592 :=
  join_scan 15 65536 98304 6542 9439 9592 rfl scan15_65536 scan15_98304

private theorem scan17_0 : indexScan 17 0 0 = some 9592 :=
  join_scan 16 0 65536 0 6542 9592 rfl scan16_0 scan16_65536

theorem finite_index_test {p : ℕ} (hp : p.Prime) (hle : p ≤ 100000) :
    indexTest (Nat.primeCounting p) p = true := by
  have hh := (indexScan_sound 17 0 0 9592 scan17_0 (Nat.count_zero _).symm).2 p (Nat.zero_le _)
    (by omega : p < 0+2^17) (by simp [indexPrime,hle,(tested hle).mpr hp])
  have he : indexCount (p+1) = Nat.primeCounting p := by
    change Nat.count _ _=Nat.count Nat.Prime _
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro n hn
    have h : n ≤ 100000 := (Nat.le_of_lt_succ (mem_range.mp hn)).trans hle
    simp [indexPrime,h,tested h]
  rwa [he] at hh

end Dobrowolski.PrimeCounting
