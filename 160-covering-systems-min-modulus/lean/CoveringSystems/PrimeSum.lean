import CoveringSystems.PrimeCount
import CoveringSystems.FiniteCut

namespace CoveringSystems.PrimeCount

def weighted (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => weighted f n + (n+1)*(f (n+1)).toNat

def primeSum := weighted Schedule.primeTest

def phiSum (n k : Nat) := weighted (free k) n

def triangle (n : Nat) := n*(n+1)/2

theorem triangle_succ (n : Nat) : triangle (n+1)=triangle n+(n+1) := by
  have he : (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 := by grind only
  unfold triangle; rw [he,Nat.add_mul_div_right _ _ (by decide : 0<2)]

theorem phiSum_zero (n : Nat) : phiSum n 0=triangle n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : free 0 (n+1)=true := (free_iff ..).mpr (by intro p hp h; have := h.two; omega)
    rw [triangle_succ,← ih]; change phiSum n 0+(n+1)*(free 0 (n+1)).toNat=_; simp [hz]

theorem phiSum_next (n k : Nat) : phiSum n (k+1) =
    if Schedule.primeTest (k+1) then phiSum n k-(k+1)*phiSum (n/(k+1)) k else phiSum n k := by
  by_cases hp : Schedule.primeTest (k+1)=true
  · rw [ite_eq_left hp]
    suffices eq : phiSum n (k+1)+(k+1)*phiSum (n/(k+1)) k=phiSum n k by omega
    induction n with
    | zero => simp [phiSum,weighted]
    | succ n ih =>
      change (phiSum n (k+1)+(n+1)*(free (k+1) (n+1)).toNat)+_=phiSum n k+(n+1)*(free k (n+1)).toNat
      rw [free_next,hp]
      by_cases h : k+1 ∣ n+1
      · rw [Nat.succ_div_of_dvd h]
        have he := Nat.mul_div_cancel' h
        have hf := free_prime_mul ((Schedule.primeTest_spec _).mp hp) ((n+1)/(k+1))
        rw [Nat.add_one_sub_one,he,Nat.succ_div_of_dvd h] at hf
        rw [Nat.succ_div_of_dvd h] at he
        change _+(k+1)*(phiSum (n/(k+1)) k+(n/(k+1)+1)*(free k (n/(k+1)+1)).toNat)=_
        rw [← hf]
        simp only [decide_eq_true h,Bool.not_true,Bool.or_self,Bool.and_false,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
        rw [Nat.mul_add,← Nat.mul_assoc,he]; omega
      · rw [Nat.succ_div_of_not_dvd h]; simp [h]; omega
  · rw [ite_eq_right hp]
    have hn : Schedule.primeTest (k+1)=false := Bool.eq_false_iff.mpr hp
    induction n with
    | zero => rfl
    | succ n ih =>
      change phiSum n (k+1)+(n+1)*(free (k+1) (n+1)).toNat=phiSum n k+(n+1)*(free k (n+1)).toNat
      simp [ih,free_next,hn]

theorem phiSum_small {n k : Nat} (h : n ≤ k) : phiSum n k = min 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : n+1 < (k+1)^2 := by have := Nat.mul_le_mul (Nat.le_refl (k+1)) (by omega : 1 ≤ k+1); rw [← Nat.pow_two,Nat.mul_one] at this; omega
    have hh := below_square (Nat.succ_pos n) hl
    change phiSum n k+(n+1)*(free k (n+1)).toNat = _
    rw [ih (by omega)]
    cases n with
    | zero => rw [hh.mpr (Or.inl rfl)]; rfl
    | succ n =>
      have hz : free k (n+1+1)=false := by cases he : free k (n+1+1) <;> first | rfl | have := hh.mp he; omega
      rw [hz]; simp

theorem phiSum_square {n k : Nat} (hk : k≤n) (hn : 0<k) (hu : n < (k+1)^2) :
    phiSum n k+primeSum k=1+primeSum n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; rw [phiSum_small (Nat.le_refl _)]; simp
    · have H := ih (by omega) (by omega)
      have hh := below_square (Nat.succ_pos n) hu
      have hb : free k (n+1) = Schedule.primeTest (n+1) := by
        apply Bool.eq_iff_iff.mpr
        rw [hh,Schedule.primeTest_spec]
        constructor
        · rintro (h | ⟨_,h⟩) <;> first | omega | exact h
        · intro h; exact Or.inr ⟨by omega,h⟩
      change phiSum n k+(n+1)*(free k (n+1)).toNat+primeSum k=1+(primeSum n+(n+1)*(Schedule.primeTest (n+1)).toNat)
      rw [hb]; omega

theorem finiteStage_sum (N H : Nat) : ((R4.finiteStages N H).map PrimeStage.prime).sum=primeSum N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold R4.finiteStages at ih ⊢
    rw [List.range_succ,List.filterMap_append,List.map_append,List.sum_append,ih]
    change _ = primeSum N+(N+1)*(Schedule.primeTest (N+1)).toNat
    cases he : Schedule.primeTest (N+1) <;> simp [Schedule.entry,he]

end CoveringSystems.PrimeCount
