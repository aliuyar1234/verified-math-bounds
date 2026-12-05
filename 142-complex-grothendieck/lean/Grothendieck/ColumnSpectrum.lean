import Grothendieck.PreparedSpectrum
import Grothendieck.ColumnProposal

namespace Grothendieck.Harmonic

abbrev RadialInput := (m : Fin 50) → (i : Fin 96) → Radial.CertifiedColumn i.val m.val

private theorem split_sizes {D E : ℕ} (h : D+E≤1219) (k : Fin 97)
    {i : Fin (D+1)} {j : Fin (E+1)} (hi : splits D (mode k)=some i)
    (hj : splits E (1-mode k)=some j) :
    let m := chargeGap i.val (D-i.val)
    let l := chargeGap j.val (E-j.val)
    m<50 ∧ l<50 ∧ orderOf i.val (D-i.val)<Radial.columnCount m ∧
        orderOf j.val (E-j.val)<Radial.columnCount l := by
  have ha := (splits_iff ..).mp hi
  have hb := (splits_iff ..).mp hj
  have := i.isLt
  have := j.isLt
  have := k.isLt
  simp only [mode] at ha hb
  dsimp only [chargeGap,orderOf,Radial.columnCount]
  omega

def tickMode (table : RadialInput) (s : Array ℤ) (k : Fin 97) (D E : ℕ) : ℕ :=
  match splits D (mode k), splits E (1-mode k) with
  | some i,some j =>
    let m := chargeGap i.val (D-i.val)
    let l := chargeGap j.val (E-j.val)
    let u := orderOf i.val (D-i.val)
    let v := orderOf j.val (E-j.val)
    if h : m<50 ∧ l<50 then
      quantizedEnergy (cellNumerator s k (fun a => (table ⟨m,h.1⟩ a).word)
        (fun a => (table ⟨l,h.2⟩ a).word) u v) u m v l
    else 0
  | _,_ => 0

private theorem contains_center (t : RadialInput) (m : Fin 50) {u : ℕ} (h : u<Radial.columnCount m.val) (i : Fin 96) :
    (GridBox.mk (Radial.columnDigit (t m i).word u-1) (Radial.columnDigit (t m i).word u+2)).Contains
      Radial.shortGrid (normCell i u m.val) := by
  simpa only [normCell,edge,Radial.endpoint,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
    Fin.val_castSucc,Fin.val_succ] using (t m i).contains h

theorem tickMode_error (t : RadialInput) (s : Array ℤ) (k : Fin 97) {D E : ℕ} (h : D+E≤1219) :
    |oneMode s k D E-(tickMode t s k D E:ℝ)/energyGrid|≤2/10^18 := by
  unfold oneMode tickMode
  cases hi : splits D (mode k) with
  | none => norm_num
  | some i =>
    cases hj : splits E (1-mode k) with
    | none => norm_num
    | some j =>
      dsimp only
      obtain ⟨hm,hl,hu,hv⟩ := split_sizes h k hi hj
      rw [dite_eq_left ⟨hm,hl⟩]
      have he := normalized_energy s k i.val (D-i.val) j.val (E-j.val)
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)] at he
      rw [he]
      exact quantizedEnergy_error _ _ _ _ _ _ _ _ (contains_center t ⟨_,hm⟩ hu) (contains_center t ⟨_,hl⟩ hv)

end Grothendieck.Harmonic
