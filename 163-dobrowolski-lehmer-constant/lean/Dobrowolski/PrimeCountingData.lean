import Dobrowolski.PrimeEstimates
import Mathlib.Data.Nat.Prime.Factorial

namespace Dobrowolski.PrimeCounting

open Finset Real Chebyshev
open Nat (primesLE mem_primesLE primesLE_card_eq_primeCounting)

set_option maxRecDepth 8192

def binWeight (p : ℕ) := (100000^8/p^8).log2

def atom (p : ℕ) : ℕ × ℕ :=
  if p ≤ 100000 ∧ Certificates.primeTest p = true then (binWeight p,1) else (0,0)

def moments : ℕ → ℕ → ℕ × ℕ
  | 0, l => atom l
  | k+1, l => moments k l + moments k (l+2^k)

theorem moments_sum (k l : ℕ) : moments k l = ∑ n ∈ Ico l (l+2^k), atom n := by
  induction k generalizing l with
  | zero => simp [moments]
  | succ k ih =>
    rw [moments,ih,ih,Finset.sum_Ico_consecutive atom (Nat.le_add_right l (2^k)) (Nat.le_add_right (l+2^k) (2^k))]
    congr 2
    rw [pow_succ]
    omega

theorem tested {p : ℕ} (h : p ≤ 100000) : Certificates.primeTest p = true ↔ p.Prime := by
  refine ⟨Certificates.primeTest_sound, ?_⟩
  intro hp
  unfold Certificates.primeTest
  split
  · exact decide_eq_true hp
  · rename_i hsmall
    exact decide_eq_true ⟨h,hp.coprime_factorial_of_lt (lt_of_not_ge hsmall)⟩

private theorem block0 : moments 12 0 = (28181,564) := by decide +kernel
private theorem block1 : moments 12 4096 = (14827,464) := by decide +kernel
private theorem block2 : moments 12 8192 = (11429,441) := by decide +kernel
private theorem block3 : moments 12 12288 = (9470,431) := by decide +kernel
private theorem block4 : moments 12 16384 = (7832,412) := by decide +kernel
private theorem block5 : moments 12 20480 = (6907,413) := by decide +kernel
private theorem block6 : moments 12 24576 = (5882,399) := by decide +kernel
private theorem block7 : moments 12 28672 = (5110,388) := by decide +kernel
private theorem block8 : moments 12 32768 = (4610,396) := by decide +kernel
private theorem block9 : moments 12 36864 = (3952,380) := by decide +kernel
private theorem block10 : moments 12 40960 = (3619,390) := by decide +kernel
private theorem block11 : moments 12 45056 = (3055,373) := by decide +kernel
private theorem block12 : moments 12 49152 = (2749,381) := by decide +kernel
private theorem block13 : moments 12 53248 = (2408,382) := by decide +kernel
private theorem block14 : moments 12 57344 = (2023,365) := by decide +kernel
private theorem block15 : moments 12 61440 = (1752,363) := by decide +kernel
private theorem block16 : moments 12 65536 = (1456,364) := by decide +kernel
private theorem block17 : moments 12 69632 = (1223,375) := by decide +kernel
private theorem block18 : moments 12 73728 = (1032,368) := by decide +kernel
private theorem block19 : moments 12 77824 = (720,360) := by decide +kernel
private theorem block20 : moments 12 81920 = (543,354) := by decide +kernel
private theorem block21 : moments 12 86016 = (364,364) := by decide +kernel
private theorem block22 : moments 12 90112 = (134,360) := by decide +kernel
private theorem block23 : moments 12 94208 = (0,352) := by decide +kernel
private theorem block24 : moments 12 98304 = (0,153) := by decide +kernel
private theorem block25 : moments 12 102400 = (0,0) := by decide +kernel
private theorem block26 : moments 12 106496 = (0,0) := by decide +kernel
private theorem block27 : moments 12 110592 = (0,0) := by decide +kernel
private theorem block28 : moments 12 114688 = (0,0) := by decide +kernel
private theorem block29 : moments 12 118784 = (0,0) := by decide +kernel
private theorem block30 : moments 12 122880 = (0,0) := by decide +kernel
private theorem block31 : moments 12 126976 = (0,0) := by decide +kernel


private theorem join (k l r : ℕ) (a b c : ℕ × ℕ)
    (hr : l+2^k=r) (hl : moments k l=a) (ht : moments k r=b) (hs : a+b=c) :
    moments (k+1) l=c := by
  rw [moments,hr,hl,ht,hs]

private theorem moments_13_0 : moments 13 0 = (43008,1028) :=
  join 12 0 4096 (28181,564) (14827,464) (43008,1028) rfl block0 block1 rfl

private theorem moments_13_8192 : moments 13 8192 = (20899,872) :=
  join 12 8192 12288 (11429,441) (9470,431) (20899,872) rfl block2 block3 rfl

private theorem moments_13_16384 : moments 13 16384 = (14739,825) :=
  join 12 16384 20480 (7832,412) (6907,413) (14739,825) rfl block4 block5 rfl

private theorem moments_13_24576 : moments 13 24576 = (10992,787) :=
  join 12 24576 28672 (5882,399) (5110,388) (10992,787) rfl block6 block7 rfl

private theorem moments_13_32768 : moments 13 32768 = (8562,776) :=
  join 12 32768 36864 (4610,396) (3952,380) (8562,776) rfl block8 block9 rfl

private theorem moments_13_40960 : moments 13 40960 = (6674,763) :=
  join 12 40960 45056 (3619,390) (3055,373) (6674,763) rfl block10 block11 rfl

private theorem moments_13_49152 : moments 13 49152 = (5157,763) :=
  join 12 49152 53248 (2749,381) (2408,382) (5157,763) rfl block12 block13 rfl

private theorem moments_13_57344 : moments 13 57344 = (3775,728) :=
  join 12 57344 61440 (2023,365) (1752,363) (3775,728) rfl block14 block15 rfl

private theorem moments_13_65536 : moments 13 65536 = (2679,739) :=
  join 12 65536 69632 (1456,364) (1223,375) (2679,739) rfl block16 block17 rfl

private theorem moments_13_73728 : moments 13 73728 = (1752,728) :=
  join 12 73728 77824 (1032,368) (720,360) (1752,728) rfl block18 block19 rfl

private theorem moments_13_81920 : moments 13 81920 = (907,718) :=
  join 12 81920 86016 (543,354) (364,364) (907,718) rfl block20 block21 rfl

private theorem moments_13_90112 : moments 13 90112 = (134,712) :=
  join 12 90112 94208 (134,360) (0,352) (134,712) rfl block22 block23 rfl

private theorem moments_13_98304 : moments 13 98304 = (0,153) :=
  join 12 98304 102400 (0,153) (0,0) (0,153) rfl block24 block25 rfl

private theorem moments_13_106496 : moments 13 106496 = (0,0) :=
  join 12 106496 110592 (0,0) (0,0) (0,0) rfl block26 block27 rfl

private theorem moments_13_114688 : moments 13 114688 = (0,0) :=
  join 12 114688 118784 (0,0) (0,0) (0,0) rfl block28 block29 rfl

private theorem moments_13_122880 : moments 13 122880 = (0,0) :=
  join 12 122880 126976 (0,0) (0,0) (0,0) rfl block30 block31 rfl

private theorem moments_14_0 : moments 14 0 = (63907,1900) :=
  join 13 0 8192 (43008,1028) (20899,872) (63907,1900) rfl moments_13_0 moments_13_8192 rfl

private theorem moments_14_16384 : moments 14 16384 = (25731,1612) :=
  join 13 16384 24576 (14739,825) (10992,787) (25731,1612) rfl moments_13_16384 moments_13_24576 rfl

private theorem moments_14_32768 : moments 14 32768 = (15236,1539) :=
  join 13 32768 40960 (8562,776) (6674,763) (15236,1539) rfl moments_13_32768 moments_13_40960 rfl

private theorem moments_14_49152 : moments 14 49152 = (8932,1491) :=
  join 13 49152 57344 (5157,763) (3775,728) (8932,1491) rfl moments_13_49152 moments_13_57344 rfl

private theorem moments_14_65536 : moments 14 65536 = (4431,1467) :=
  join 13 65536 73728 (2679,739) (1752,728) (4431,1467) rfl moments_13_65536 moments_13_73728 rfl

private theorem moments_14_81920 : moments 14 81920 = (1041,1430) :=
  join 13 81920 90112 (907,718) (134,712) (1041,1430) rfl moments_13_81920 moments_13_90112 rfl

private theorem moments_14_98304 : moments 14 98304 = (0,153) :=
  join 13 98304 106496 (0,153) (0,0) (0,153) rfl moments_13_98304 moments_13_106496 rfl

private theorem moments_14_114688 : moments 14 114688 = (0,0) :=
  join 13 114688 122880 (0,0) (0,0) (0,0) rfl moments_13_114688 moments_13_122880 rfl

private theorem moments_15_0 : moments 15 0 = (89638,3512) :=
  join 14 0 16384 (63907,1900) (25731,1612) (89638,3512) rfl moments_14_0 moments_14_16384 rfl

private theorem moments_15_32768 : moments 15 32768 = (24168,3030) :=
  join 14 32768 49152 (15236,1539) (8932,1491) (24168,3030) rfl moments_14_32768 moments_14_49152 rfl

private theorem moments_15_65536 : moments 15 65536 = (5472,2897) :=
  join 14 65536 81920 (4431,1467) (1041,1430) (5472,2897) rfl moments_14_65536 moments_14_81920 rfl

private theorem moments_15_98304 : moments 15 98304 = (0,153) :=
  join 14 98304 114688 (0,153) (0,0) (0,153) rfl moments_14_98304 moments_14_114688 rfl

private theorem moments_16_0 : moments 16 0 = (113806,6542) :=
  join 15 0 32768 (89638,3512) (24168,3030) (113806,6542) rfl moments_15_0 moments_15_32768 rfl

private theorem moments_16_65536 : moments 16 65536 = (5472,3050) :=
  join 15 65536 98304 (5472,2897) (0,153) (5472,3050) rfl moments_15_65536 moments_15_98304 rfl

theorem checked_moments : moments 17 0 = (119278,9592) :=
  join 16 0 65536 (113806,6542) (5472,3050) (119278,9592) rfl moments_16_0 moments_16_65536 rfl

end Dobrowolski.PrimeCounting
