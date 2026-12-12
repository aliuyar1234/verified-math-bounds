module

public import Track175.Interval.TestGrid
public import Track175.Interval.MiddleDigit
public import Track175.Interval.RadialSlots
public import Track175.Background

@[expose] public section

namespace Track175.Interval.Grid
open Words Exact ScalarBook Finset
set_option maxHeartbeats 600000

theorem floor_mod {i n : ℕ} (hi : i < n) (x : ℤ) :
    (x / (B:ℤ)^i) % B = digit ((x % (B:ℤ)^n).toNat) i := by
  let y := (x % (B:ℤ)^n).toNat
  have he : (y:ℤ) = x % (B:ℤ)^n := Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos bpos _).ne')
  change _ = (digit y i:ℤ)
  rw [digit,Int.natCast_emod,Int.natCast_ediv,he,Nat.cast_pow]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  rw [Int.emod_def x ((B:ℤ)^n),hk,pow_add,pow_succ,mul_assoc ((B:ℤ)^i) (B:ℤ),
    mul_assoc ((B:ℤ)^i),Int.sub_mul_ediv_left _ _ (pow_pos bpos _).ne',
    mul_assoc,Int.sub_mul_emod_self_left]

theorem check_positive {x v e : ℤ} {k : ℕ} (hk : k < 27200)
    (h : check x) (hx : Slot (95+k) x v e) (he : e < B) (hv : |v| ≤ 2^190) :
    -1 ≤ v := by
  let i := 95+k
  let w := x / (B:ℤ)^i
  have hu := small_le h (by decide) hk
  rw [digit_drop] at hu
  have hl : w % B ≤ 2^150 := by
    unfold w
    rw [floor_mod (n := 27295) (by unfold i; omega)]
    unfold i
    omega
  have hh : mid x i = w % B := by
    unfold mid
    rw [Int.add_mul_ediv_right _ _ (pow_pos bpos i).ne',← Int.emod_add_emod]
    have hw := Int.emod_nonneg w bpos.ne'
    change (w%B+(B:ℤ)/2)%B-(B:ℤ)/2 = _
    rw [Int.emod_eq_of_lt (by unfold B at *; omega) (by unfold B at *; omega),add_sub_cancel_right]
  have hb : |mid x i - v| ≤ 1 := mid_error hx he hv
  rw [hh,abs_le] at hb
  have := Int.emod_nonneg w bpos.ne'
  omega

theorem select_weight {t : Table} {j : ℕ} (h : rowOK t j) :
    (∑ i ∈ range 96, at2 t j i) = norm j ∧
      (∑ i ∈ range 96, |rounded t j i|) ≤ 3*H ∧ 0 < norm j := by
  rw [range_list,range_list]
  exact of_decide_eq_true h

theorem slot_sum {i : ℕ} {x v e : ℕ → ℤ} {s : Finset ℕ}
    (h : ∀ j ∈ s, Slot i (x j) (v j) (e j)) :
    Slot i (∑ j ∈ s, x j) (∑ j ∈ s, v j) (∑ j ∈ s, e j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Slot.zero i
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj,sum_insert hj]
    exact (h j (by simp)).add (ih fun _ hz => h _ (mem_insert_of_mem hz))

theorem grid_lower {t : Table} {y k j : ℕ}
    (hy : ∀ i < 27295, digit y i ≤ 2^50) (hk : k < 27200)
    (hr : rowOK t j) (hl : lower t y j) :
    threshold - 1 ≤ ∑ i ∈ range 96, rounded t j i * digit y (k+i) := by
  have hb (i : ℕ) (hi : i ∈ range 96) :
      Slot (95+k) (rounded t j i * (B:ℤ)^(95-i) * y)
        (rounded t j i * digit y (k+i)) (|rounded t j i| * (2*(↑((2:ℕ)^50):ℤ))) := by
    have := mem_range.mp hi
    have hd := natural_slot (i := k+i) (m := 2^50) (y := y) (fun _ hu => hy _ (by omega))
    have ht := (shift_slots hd (95-i)).mul (rounded t j i)
    rwa [show 95-i+(k+i)=95+k by omega,← mul_assoc] at ht
  have hx := slot_sum hb
  rw [← sum_mul,← sum_mul,range_list (fun i => rounded t j i * (B:ℤ)^(95-i))] at hx
  have hu := shift_slots ((unit_slot hk).mul threshold) 95
  rw [mul_one] at hu
  have hm := (select_weight hr).2.1
  have ha : |∑ i ∈ range 96, rounded t j i * digit y (k+i)| ≤ (3*H)*2^50 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : (0:ℤ) ≤ 2^50))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy (k+i) (by omega)) (abs_nonneg _)
  have he := check_positive hk hl (hx.sub hu)
    (by norm_num [B,threshold,H] at hm ⊢; linarith only [hm])
    (by rw [abs_le]; rw [abs_le] at ha; norm_num [H,threshold] at ha ⊢; omega)
  linarith only [he]

end Track175.Interval.Grid
