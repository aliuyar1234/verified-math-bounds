module

public import Track175.Interval.BookAll
public import Track175.Interval.SamplesWord

@[expose] public section

namespace Track175.Interval.Grid
open Words Exact Record
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem book_link : Y = lead+B^48*word1n27247 := by decide +kernel

theorem mirror : lead < B^48 ∧ digit lead 47 = 1000010479265 ∧
    ∀ i : Fin 47, digit lead i = digit (assemble samples1) (46-i.val) := by decide +kernel

theorem book_start {i : ℕ} (hi : i < 48) :
    digit Y i ≤ 2^50 ∧ |witness (((i:ℝ)-47)/2) - digit Y i| ≤ 310000 := by
  rw [book_link,digit_low hi]
  by_cases hh : i = 47
  · rw [hh,mirror.2.1]
    norm_num [origin]
  have hs : Block 1 256 (assemble samples1) := of_batch verified1 (by decide +kernel)
  have he := mirror.2.2 ⟨i,by omega⟩
  change digit lead i = digit (assemble samples1) (46-i) at he
  rw [he,show ((i:ℝ)-47)/2 = -(((1+(46-i):ℕ):ℝ)/2) by
    rw [Nat.cast_add,Nat.cast_sub (by omega)]; push_cast; ring,sample_even]
  exact ⟨hs.bound _ (by omega),hs.close _ (by omega)⟩

theorem book_valid {i : ℕ} (hi : i < 27295) :
    digit Y i ≤ 2^50 ∧ |witness (((i:ℝ)-47)/2) - digit Y i| ≤ 310000 := by
  by_cases ht : i < 48
  · exact book_start ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
  rw [book_link,digit_shift mirror.1,show (((48+j:ℕ):ℝ)-47)/2 = ((1+j:ℕ):ℝ)/2 by push_cast; ring]
  exact ⟨span1n27247.bound _ (by omega),span1n27247.close _ (by omega)⟩

end Track175.Interval.Grid
