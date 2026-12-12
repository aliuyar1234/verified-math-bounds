module

public import Track175.Interval.PositiveDigit
public import Track175.Interval.ScalarError

@[expose] public section

noncomputable section
namespace Track175.Interval.Grid
open Words Exact Record Finset
set_option maxHeartbeats 650000

def here (k i : ℕ) := witness ((((k+i:ℕ):ℝ)-47)/2)

def Accurate (y : ℕ) := ∀ i < 27295, digit y i ≤ 2^50 ∧
  |witness (((i:ℝ)-47)/2) - digit y i| ≤ 310000

theorem rounded_le {t : Table} {j : ℕ} (hr : rowOK t j) (i : ℕ) :
    |(H:ℝ)*at2 t j i/(norm j:ℝ) - rounded t j i| ≤ 1 := by
  have hn := (select_weight hr).2.2
  have hh := floor_error (H * at2 t j i) (d := (norm j).toNat) (by omega)
  rw [Int.toNat_of_nonneg hn.le,← rounded,Int.cast_mul,← Int.cast_natCast,
    Int.toNat_of_nonneg hn.le,abs_sub_comm] at hh
  exact hh

theorem entry_loss {t : Table} {y k j : ℕ} (hy : Accurate y) (hk : k < 27200)
    (hr : rowOK t j) (i : ℕ) (hi : i < 96) :
    (rounded t j i:ℝ)*digit y (k+i) - (2^51+|(rounded t j i:ℝ)| * 310000) ≤
      ((H:ℝ)/(norm j:ℝ)) * ((at2 t j i:ℝ)*here k i) := by
  obtain ⟨hb,hc⟩ := hy (k+i) (by omega)
  change |here k i - digit y (k+i)| ≤ 310000 at hc
  have ht : |here k i| ≤ 2^51 := by
    have hm : (digit y (k+i):ℝ) ≤ 2^50 := by exact_mod_cast hb
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hc, Nat.cast_nonneg (α := ℝ) (digit y (k+i))]
  have hh := mul_le_mul (rounded_le hr i) ht (abs_nonneg _) zero_le_one
  have hg := mul_le_mul_of_nonneg_left hc (abs_nonneg (rounded t j i:ℝ))
  rw [← abs_mul,abs_le] at hh hg
  rw [div_eq_mul_inv] at hh ⊢
  linarith only [hh,hg]

theorem row_bound {t : Table} {y k j : ℕ} (hy : Accurate y) (hk : k < 27200)
    (hr : rowOK t j) (hl : lower t y j) :
    75000 * (norm j:ℝ) ≤ ∑ i ∈ range 96, (at2 t j i:ℝ) * here k i := by
  have hg : ((threshold:ℝ)-1) ≤
      ∑ i ∈ range 96, (rounded t j i:ℝ)*digit y (k+i) := by
    exact_mod_cast grid_lower (fun _ hi => (hy _ hi).1) hk hr hl
  have hm : (∑ i ∈ range 96, |(rounded t j i:ℝ)|) ≤ 3*(H:ℝ) := by
    exact_mod_cast (select_weight hr).2.1
  have he := sum_le_sum (s := range 96) (fun i hi => entry_loss hy hk hr i (mem_range.mp hi))
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,← mul_sum] at he
  have hn : (0:ℝ) < norm j := by exact_mod_cast (select_weight hr).2.2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (H:ℝ)/(norm j:ℝ) by
    unfold H; positivity)
  rw [show (H:ℝ)/(norm j:ℝ)*(75000*norm j) = H*75000 by field_simp]
  norm_num [threshold,H] at hm he hg ⊢
  linarith only [hm,he,hg]

end Track175.Interval.Grid
