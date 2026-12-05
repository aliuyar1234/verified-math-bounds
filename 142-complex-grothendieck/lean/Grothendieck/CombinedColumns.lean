import Grothendieck.ModeGeometry
import Grothendieck.DigitSums
import Grothendieck.AngularError

open Finset
namespace Grothendieck.Harmonic

def modeColumn (k : Fin 97) (w : ℕ → ℤ) (E : ℕ) : ℤ :=
  match splits E (1-mode k) with
  | none => 0
  | some j => w (orderOf j.val (E-j.val))*tickRadix^((leftFreq k).val/2)

private theorem modeColumn_digit (k : Fin 97) (w : ℕ → ℤ) (D E : ℕ) (odd : (D+E)%2=1) :
    getDigit tickRadix 0 (modeColumn k w E) (D/2)=(modeTickValue k w D E:ℤ) := by
  unfold modeColumn modeTickValue
  cases hj : splits E (1-mode k) with
  | none =>
    cases splits D (mode k) <;> simp [getDigit]
  | some j =>
    have he := (split_geometry _ _ hj).2
    change E=2*orderOf j.val (E-j.val)+(rightFreq k).val at he
    have hm := (off_facts k).1
    rw [shift_digit (by decide : (0:ℤ)<tickRadix)]
    cases hi : splits D (mode k) with
    | none =>
      have hh : ¬((leftFreq k).val/2≤D/2) := by
        intro hh
        obtain ⟨i,hs,_⟩ := split_of_size D (D/2-(leftFreq k).val/2) (mode k)
          (by change D=2*(D/2-(leftFreq k).val/2)+(leftFreq k).val; omega)
        rw [hi] at hs
        contradiction
      simp only [ite_eq_right hh,Nat.cast_zero]
    | some i =>
      have hd := (split_geometry _ _ hi).2
      change D=2*orderOf i.val (D-i.val)+(leftFreq k).val at hd
      rw [ite_eq_left (by omega : (leftFreq k).val/2≤D/2),show D/2-(leftFreq k).val/2=orderOf i.val (D-i.val) by omega]
      symm
      apply Int.toNat_of_nonneg
      unfold getDigit
      exact sub_nonneg.mpr (Int.emod_nonneg _ (by decide : tickRadix≠0))

private theorem tickMode_lt (t : RadialInput) (s : Array ℤ) (k : Fin 97) (D E : ℕ) :
    (tickMode t s k D E:ℤ)<2^193 := by
  unfold tickMode
  cases splits D (mode k) with
  | none => exact (by decide : (0:ℤ)<2^193)
  | some i =>
    cases splits E (1-mode k) with
    | none => exact (by decide : (0:ℤ)<2^193)
    | some j =>
      dsimp only
      split
      · let u := orderOf i.val (D-i.val)
        let v := orderOf j.val (E-j.val)
        let m := chargeGap i.val (D-i.val)
        let h := chargeGap j.val (E-j.val)
        rename_i H
        let L (a : Fin 96) := (t ⟨m,H.1⟩ a).word
        let R (a : Fin 96) := (t ⟨h,H.2⟩ a).word
        have hh := quantizedEnergy_digit_bound (projectionWord (u+1) s k L R v) u u m v h
        rw [show getDigit productRadix productBias (projectionWord (u+1) s k L R v) u=_ from
          projectionWord_digit (u+1) s k L R v ⟨u,Nat.lt_succ_self _⟩] at hh
        exact hh
      · decide

def combinedColumn (w : Fin 97 → ℕ → ℤ) (E : ℕ) := ∑ k : Fin 97, modeColumn k (w k) E

def columnTicks (word : ℤ) (D E : ℕ) : ℕ :=
  if (D+E)%2=1 then (getDigit tickRadix 0 word (D/2)).toNat else 0

private theorem modeTick_even (k : Fin 97) (w : ℕ → ℤ) (D E : ℕ) (hh : (D+E)%2≠1) :
    modeTickValue k w D E=0 := by
  unfold modeTickValue
  cases hi : splits D (mode k) with
  | none => rfl
  | some i =>
    cases hj : splits E (1-mode k) with
    | none => rfl
    | some j =>
      have hd := (split_geometry _ _ hi).2
      have he := (split_geometry _ _ hj).2
      change D=2*orderOf i.val (D-i.val)+(leftFreq k).val at hd
      change E=2*orderOf j.val (E-j.val)+(rightFreq k).val at he
      have := (off_facts k).1
      omega

theorem combinedColumn_correct (t : RadialInput) (s : Array ℤ) {cut D E : ℕ}
    (bank : (k : Fin 97) → PhysicalMode t s k cut) (h : D+E<2*cut) :
    columnTicks (combinedColumn (fun k => (bank k).word) E) D E=tickSum t s D E := by
  unfold columnTicks combinedColumn tickSum
  split
  next ho =>
    have hi (d : ℕ) (hd : d+E<2*cut) (he : (d+E)%2=1) (k : Fin 97) :
        getDigit tickRadix 0 (modeColumn k (bank k).word E) (d/2)=(tickMode t s k d E:ℤ) := by
      rw [modeColumn_digit k _ _ _ he,modeTickValue_correct _ _ _ (bank k) hd]
    have hc (j : ℕ) (hj : j≤D/2) : ∑ k : Fin 97,getDigit tickRadix 0 (modeColumn k (bank k).word E) j<tickRadix := by
      let d := 2*j+D%2
      have hd : d+E<2*cut := by dsimp [d]; omega
      have he : (d+E)%2=1 := by dsimp [d]; omega
      have heq : d/2=j := by dsimp [d]; omega
      rw [← heq]
      simp_rw [hi d hd he]
      calc
        _ ≤ ∑ _k : Fin 97,(2:ℤ)^193 := sum_le_sum fun k _ => (tickMode_lt t s k d E).le
        _ = 97*2^193 := by simp
        _ < _ := by decide
    rw [sum_digits _ (by decide) _ _ hc]
    simp only [hi D h ho,← Nat.cast_sum,Int.toNat_natCast]
  next ho =>
    symm
    apply sum_eq_zero
    intro k _
    rw [← modeTickValue_correct t s k (bank k) h,modeTick_even _ _ _ _ ho]

end Grothendieck.Harmonic
