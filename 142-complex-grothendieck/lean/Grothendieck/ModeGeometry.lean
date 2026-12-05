import Grothendieck.ColumnSpectrum
import Grothendieck.ModeBank

namespace Grothendieck.Harmonic

def magnitude (z : ℤ) := z.toNat+(-z).toNat

private theorem frequency_bounds : ∀ k : Fin 97, magnitude (mode k)<50 ∧ magnitude (1-mode k)<50 := by
  decide +kernel

def leftFreq (k : Fin 97) : Fin 50 := ⟨magnitude (mode k),(frequency_bounds k).1⟩
def rightFreq (k : Fin 97) : Fin 50 := ⟨magnitude (1-mode k),(frequency_bounds k).2⟩
def off (k : Fin 97) := ((leftFreq k).val+(rightFreq k).val-1)/2

theorem off_facts : ∀ k : Fin 97,
    (leftFreq k).val+(rightFreq k).val=2*off k+1 ∧ 610-off k≤Radial.columnCount (leftFreq k).val := by
  decide +kernel

theorem split_geometry (d : ℕ) (z : ℤ) {i : Fin (d+1)} (hi : splits d z=some i) :
    chargeGap i.val (d-i.val)=magnitude z ∧ d=2*orderOf i.val (d-i.val)+magnitude z := by
  have hh := (splits_iff ..).mp hi
  have := i.isLt
  simp only [chargeGap,magnitude,orderOf]
  omega

theorem split_of_size (n u : ℕ) (z : ℤ) (hn : n=2*u+magnitude z) :
    ∃ i : Fin (n+1), splits n z=some i ∧ orderOf i.val (n-i.val)=u := by
  let a := u+(-z).toNat
  have ha : a<n+1 := by dsimp [a,magnitude] at *; omega
  refine ⟨⟨a,ha⟩,(splits_iff ..).2 ?_,?_⟩ <;> dsimp only [a,orderOf] <;> unfold magnitude at hn <;> omega

structure ModeValues (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ) (cut : ℕ) where
  word : ℕ → ℤ
  correct : ∀ u v, off k+u+v<cut → getDigit tickRadix 0 (word v) u=
    (quantizedEnergy (cellNumerator s k left right u v) u (leftFreq k).val v (rightFreq k).val:ℤ)

def modeValuesOfRange (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ) (cut : ℕ) (hcut : cut≤610)
    (expanded : Array ℤ) (he : ∀ i : Fin 96, expanded[i.val]?.getD 0=expandWord (Radial.columnCount (leftFreq k).val) (left i))
    (table : FieldTable s k.val expanded) (r : Array ℕ) (hr : ∀ i : Fin 96, r[i.val]?.getD 0=right i)
    (data : CheckedRange (Radial.columnCount (leftFreq k).val) (leftFreq k).val (rightFreq k).val
      (cut-off k) 0 (cut-off k) table.words r) : ModeValues s k left right cut where
  word := data.word
  correct u v huv := by
    have hh := (off_facts k).2
    simpa only [hr] using data.digit s k left r expanded he table (u:=u) (v:=v) (by omega) (by omega) (by omega)

abbrev PhysicalMode (t : RadialInput) (s : Array ℤ) (k : Fin 97) (cut : ℕ) :=
  ModeValues s k (fun i => (t (leftFreq k) i).word) (fun i => (t (rightFreq k) i).word) cut

def modeTickValue (k : Fin 97) (word : ℕ → ℤ) (D E : ℕ) : ℕ :=
  match splits D (mode k),splits E (1-mode k) with
  | some i,some j => (getDigit tickRadix 0 (word (orderOf j.val (E-j.val))) (orderOf i.val (D-i.val))).toNat
  | _,_ => 0

theorem modeTickValue_correct (t : RadialInput) (s : Array ℤ) (k : Fin 97) {cut D E : ℕ}
    (bank : PhysicalMode t s k cut) (h : D+E<2*cut) :
    modeTickValue k bank.word D E=tickMode t s k D E := by
  unfold modeTickValue tickMode
  cases hi : splits D (mode k) with
  | none => rfl
  | some i =>
    cases hj : splits E (1-mode k) with
    | none => rfl
    | some j =>
      dsimp only
      obtain ⟨hm,hd⟩ := split_geometry _ _ hi
      obtain ⟨hr,he⟩ := split_geometry _ _ hj
      change chargeGap i.val (D-i.val)=(leftFreq k).val at hm
      change chargeGap j.val (E-j.val)=(rightFreq k).val at hr
      change D=2*orderOf i.val (D-i.val)+(leftFreq k).val at hd
      change E=2*orderOf j.val (E-j.val)+(rightFreq k).val at he
      have hh := (off_facts k).1
      have hl := (leftFreq k).isLt
      have hr' := (rightFreq k).isLt
      have hs : chargeGap i.val (D-i.val)<50 ∧ chargeGap j.val (E-j.val)<50 := by omega
      rw [dite_eq_left hs,bank.correct _ _ (by omega),Int.toNat_natCast]
      have hli : (⟨chargeGap i.val (D-i.val),hs.1⟩ : Fin 50)=leftFreq k := Fin.ext hm
      have hri : (⟨chargeGap j.val (E-j.val),hs.2⟩ : Fin 50)=rightFreq k := Fin.ext hr
      let words (z : Fin 50) (a : Fin 96) := (t z a).word
      change quantizedEnergy (cellNumerator s k (words (leftFreq k)) (words (rightFreq k)) _ _) _ _ _ _ =
        quantizedEnergy (cellNumerator s k (words ⟨_,hs.1⟩) (words ⟨_,hs.2⟩) _ _) _ _ _ _
      rw [congrArg words hli,congrArg words hri,hm,hr]

end Grothendieck.Harmonic
