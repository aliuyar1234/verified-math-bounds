module

public import Track175.Interval.Lanes

@[expose] public section

namespace Track175.Interval.Exact
open Words
set_option maxHeartbeats 600000

theorem radius_data :
    (∀ i : Fin 11, (B-1)*rMask i < B^m ∧ ∀ j : Fin m,
      digit ((B-1)*rMask i) j = if radius j/2^i.val%2 = 1 then B-1 else 0) ∧
    (∀ j : Fin m, 2 ≤ j.val → 48 ≤ radius j ∧ radius j ≤ 1500) := by
  decide +kernel

theorem radius_bound {j : ℕ} (hj : 2 ≤ j) (hu : j < m) :
    48 ≤ radius j ∧ radius j ≤ 1500 := radius_data.2 ⟨j,hu⟩ hj

theorem radius_mask {l j n i : ℕ} (hl : l < n) (hj : j < m) (hi : i < 11) :
    digit (fieldMask (stripesOf m n * rMask i)) (m*l+j) =
      if radius j / 2^i % 2 = 1 then B-1 else 0 := by
  have hh := radius_data.1 ⟨i,hi⟩
  rw [fieldMask,mul_comm (stripesOf m n),← mul_assoc,digit_repeat hj hl hh.1]
  exact hh.2 ⟨j,hj⟩

theorem degree_mask {l j i : ℕ} (hl : l < 256) (hj : j < m) (hi : i < 8) :
    digit (stripes (m*2^i) (2^(7-i))) (m*l+j) =
      if l / 2^i % 2 = 1 then B-1 else 0 := by
  have hd : (m*2^i + m*2^i)*2^(7-i) = m*256 := by
    rw [add_mul,mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ 7)]
    rfl
  have hm : 0 < m := by decide
  have hu : m*l+j < m*256 := by unfold m at *; omega
  rw [digit_stripes (by positivity) (hd.symm ▸ hu : m*l+j < (m*2^i+m*2^i)*2^(7-i)),
    ← Nat.div_div_eq_div_mul,add_comm (m*l),Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hj,zero_add]

def Tight (i y : ℕ) := ∀ j < i, digit y j ≤ 2^65

theorem weight_slot {i y v : ℕ} (h : Tight i y) (a mask : ℕ → ℕ)
    (ha : a 0 = 0) (hs : ∀ k, a (k+1) = a k + 2^k * (y &&& mask k))
    (p : ℕ) (hp : ∀ k < p, digit (mask k) i = if v / 2^k % 2 = 1 then B-1 else 0) :
    Slot i (a p) (↑(v%2^p)*(digit y i:ℤ)) (2^p * 2^66) := by
  induction p with
  | zero =>
    simp only [pow_zero,Nat.mod_one,Nat.cast_zero,zero_mul,one_mul,ha]
    exact (Slot.zero _).weaken (by positivity)
  | succ p ih =>
    have hm : Slot i (↑(y &&& mask p)) (digit (y &&& mask p) i) (2*(↑((2:ℕ)^65):ℤ)) := by
      apply natural_slot
      intro j hj
      rw [digit_and]
      exact Nat.and_le_left.trans (h _ hj)
    have hd : digit (y &&& mask p) i = (v/2^p%2)*digit y i := by
      rw [digit_and,hp p (by omega)]
      split
      · rename_i he
        rw [he,one_mul]
        exact (Nat.and_two_pow_sub_one_eq_mod (digit y i) 192).trans (Nat.mod_eq_of_lt (digit_lt _ _))
      · rename_i he
        rw [Nat.and_zero,show v/2^p%2 = 0 by omega,zero_mul]
    rw [hd] at hm
    have hu := (ih (fun _ hk => hp _ (by omega))).add (hm.mul (2^p))
    rw [hs,Nat.mod_pow_succ]
    rw [abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^p)] at hu
    push_cast at hu ⊢
    convert hu using 1 <;> ring

def Packed (n y : ℕ) := ∀ i < m*n, digit y i ≤ 2^65

theorem tight_of_packed {n y l j : ℕ} (h : Packed n y) (hl : l < n) (hj : j < m) :
    Tight (m*l+j) y := by
  intro i hi
  exact h i (by unfold m at *; omega)

theorem weightedR {l j y n : ℕ} (hl : l < n) (hj : 2 ≤ j) (hu : j < m)
    (h : Packed n y) :
    Slot (m*l+j) (weightR n y 11) (↑(radius j)*(digit y (m*l+j):ℤ)) (2^11 * 2^66) := by
  have ht := weight_slot (v := radius j) (tight_of_packed h hl hu)
    (weightR n y) (fun i => fieldMask (stripesOf m n * rMask i)) rfl
    (by intro k; rw [weightR]) 11 (fun _ hi => radius_mask hl hu hi)
  rwa [Nat.mod_eq_of_lt (show radius j < 2^11 by have := radius_bound hj hu; omega)] at ht

theorem weightedL {l j y : ℕ} (hl : l < 256) (hj : j < m) (h : Tight (m*l+j) y) :
    Slot (m*l+j) (weightL y 8) ((l:ℤ)*(digit y (m*l+j):ℤ)) (2^8 * 2^66) := by
  have ht := weight_slot (v := l) h (weightL y) (fun i => stripes (m*2^i) (2^(7-i))) rfl
    (by intro k; rw [weightL]) 8 (fun _ hi => degree_mask hl hj hi)
  rwa [Nat.mod_eq_of_lt (show l < 2^8 from hl)] at ht

end Track175.Interval.Exact
