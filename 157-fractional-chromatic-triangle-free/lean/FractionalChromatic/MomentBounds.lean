import FractionalChromatic.Moment

namespace FractionalChromatic.Moment

/-- Scalar recursion with the number of remaining extensions as its first index. -/
def T (d : Nat) : Nat → Nat → Rat
  | 0, _ => 0
  | t+1, s =>
    let k := 27-t
    (1 + ((k-1 : Nat) : Rat)*T d t s +
      (((d-1)*(k-s)-1 : Nat) : Rat)*T d t (s+1)) / ((d*k : Nat) : Rat)

private theorem div_le {a b k : Rat} (h : a ≤ b) (hk : 0 < k) : a/k ≤ b/k := by
  apply Rat.le_of_mul_le_mul_right (c := k) _ hk
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hk), Rat.div_mul_cancel (Rat.ne_of_gt hk)]

theorem positive_monotone {d : Nat} (hd : 0 < d) {t : Nat} (ht : t ≤ 24) (s : Nat) :
    0 ≤ T d t s ∧ T d t (s+1) ≤ T d t s := by
  induction t generalizing s with
  | zero => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    let k := 27-t
    have hk : 0 < k := by unfold k; omega
    have denom : (0 : Rat) < ((d*k : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.mul_pos hd hk)
    obtain ⟨h₁,h₁'⟩ := ih (by omega) s
    obtain ⟨h₂,h₂'⟩ := ih (by omega) (s+1)
    have h₃ := (ih (by omega) (s+2)).1
    let a : Rat := (k-1 : Nat)
    let b (i : Nat) : Rat := ((d-1)*(k-i)-1 : Nat)
    have ha : 0 ≤ a := Rat.natCast_nonneg
    have hb (i : Nat) : 0 ≤ b i := Rat.natCast_nonneg
    have hc : b (s+1) ≤ b s := Rat.natCast_le_natCast.mpr
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega : s ≤ s+1) k)) _)
    change 0 ≤ (1+a*T d t s+b s*T d t (s+1))/((d*k : Nat) : Rat) ∧
      (1+a*T d t (s+1)+b (s+1)*T d t (s+2))/((d*k : Nat) : Rat) ≤ _
    constructor
    · apply Rat.le_of_mul_le_mul_right (c := ((d*k : Nat) : Rat)) _ denom
      rw [Rat.div_mul_cancel (Rat.ne_of_gt denom), Rat.zero_mul]
      have := Rat.mul_nonneg ha h₁
      have := Rat.mul_nonneg (hb s) h₂
      grind
    · apply div_le _ denom
      have i₁ := Rat.mul_le_mul_of_nonneg_left h₁' ha
      have i₂ := Rat.mul_le_mul_of_nonneg_left h₂' (hb s)
      have i₃ := Rat.mul_le_mul_of_nonneg_right hc h₃
      change 1+a*T d t (s+1)+b (s+1)*T d t (s+2) ≤ 1+a*T d t s+b s*T d t (s+1)
      grind

private theorem parents_length (d k s D : Nat) (l : List Nat) :
    (parents d k s D l).length = l.length-1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a::b::l => simp [parents, parents_length d k (s+1) D (b::l)]
termination_by l.length

theorem row_shape {d : Nat} (hd : 0 < d) (t : Nat) (ht : t ≤ 24) :
    0 < (row d t).den ∧ (row d t).nums.length = 25-t := by
  induction t with
  | zero => simp [row]
  | succ t ih =>
    obtain ⟨hD, hN⟩ := ih (by omega)
    simp only [row, parents_length, hN]
    exact ⟨Nat.mul_pos (Nat.mul_pos hd (by omega)) hD, by omega⟩

private theorem lookup {d t : Nat} (hd : 0 < d) (ht : t ≤ 24) (i : Nat)
    (hi : i < 25-t) :
    T d t (3+i) = (((row d t).nums[i]?.getD 0 : Nat) : Rat) / ((row d t).den : Rat) := by
  induction t generalizing i with
  | zero =>
    change 0 = ((((List.replicate 25 (0 : Nat))[i]?.getD 0 : Nat) : Rat) / 1)
    rw [List.getElem?_replicate_of_lt (by omega : i < 25)]
    decide +kernel
  | succ t ih =>
    let k := 27-t
    obtain ⟨denPos, size⟩ := row_shape hd t (by omega)
    have h := parents_get d k 3 (row d t).den (row d t).nums i (by omega)
    have a := ih (by omega) i (by omega)
    have b := ih (by omega) (i+1) (by omega)
    have eqidx : 3+i+1 = 3+(i+1) := by omega
    simp only [T, row, eqidx, a, b]
    change _ = (((parents d k 3 (row d t).den (row d t).nums)[i]?.getD 0 : Nat) : Rat) /
      (↑(d*k*(row d t).den) : Rat)
    rw [h]
    have posD : (0 : Rat) < ((row d t).den : Rat) := Rat.natCast_lt_natCast.mpr denPos
    have posK : (0 : Rat) < ((d*k : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.mul_pos hd (by unfold k; omega))
    let u : Rat := (row d t).nums[i]?.getD 0
    let v : Rat := (row d t).nums[i+1]?.getD 0
    let D : Rat := (row d t).den
    let K : Rat := d*k
    let A : Rat := (k-1 : Nat)
    let B : Rat := ((d-1)*(k-(3+i))-1 : Nat)
    have divEq (u v D K A B : Rat) (hD : 0 < D) (hK : 0 < K) :
        (1+A*(u/D)+B*(v/D))/K = (D+A*u+B*v)/(K*D) := by
      have eu := Rat.div_mul_cancel (a := u) (Rat.ne_of_gt hD)
      have ev := Rat.div_mul_cancel (a := v) (Rat.ne_of_gt hD)
      have eK := Rat.div_mul_cancel (a := 1+A*(u/D)+B*(v/D)) (Rat.ne_of_gt hK)
      have eKD := Rat.div_mul_cancel (a := D+A*u+B*v) (Rat.ne_of_gt (Rat.mul_pos hK hD))
      grind
    simpa only [Rat.natCast_add, Rat.natCast_mul] using divEq u v D K A B posD
      (by simpa only [Rat.natCast_mul] using posK)

theorem root_eq (d : Nat) (hd : 0 < d) : root d = T d 24 3 := by
  have e := (lookup (d := d) (t := 24) hd (by decide) 0 (by decide)).symm
  simpa [root, rootNum, rootDen, List.headD_eq_head?_getD, List.head?_eq_getElem?] using e

end FractionalChromatic.Moment
