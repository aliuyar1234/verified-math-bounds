import Grothendieck.SpectralWitness

open Finset
namespace Grothendieck.Harmonic

def fetchMode (w : Array (ℕ → ℤ)) (k v : ℕ) := (w[k]?.getD (fun _ => 0)) v

def bankPart (w : Array (ℕ → ℤ)) (k E : ℕ) : ℤ :=
  let m := (k-48)+(48-k)
  let h := (k-49)+(49-k)
  if h≤E ∧ (E-h)%2=0 then (fetchMode w k ((E-h)/2)) <<< (200*(m/2)) else 0

def bankColumn (w : Array (ℕ → ℤ)) (E : ℕ) := sumIndices (fun k => bankPart w k E) 97

private theorem ranks_numeric : ∀ k : Fin 97,
    (leftFreq k).val=(k.val-48)+(48-k.val) ∧ (rightFreq k).val=(k.val-49)+(49-k.val) := by decide +kernel

theorem bankColumn_eq (w : Array (ℕ → ℤ)) (E : ℕ) :
    bankColumn w E=combinedColumn (fun k => fetchMode w k.val) E := by
  simp only [bankColumn,combinedColumn,sumIndices_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  obtain ⟨hl,hr⟩ := ranks_numeric k
  unfold bankPart modeColumn
  dsimp only
  rw [← hl,← hr]
  cases hj : splits E (1-mode k) with
  | none =>
    rw [ite_eq_right]
    rintro ⟨hm,hp⟩
    obtain ⟨i,hi,_⟩ := split_of_size E ((E-(rightFreq k).val)/2) (1-mode k)
      (by change E=2*((E-(rightFreq k).val)/2)+(rightFreq k).val; omega)
    rw [hj] at hi
    contradiction
  | some j =>
    have he := (split_geometry _ _ hj).2
    change E=2*orderOf j.val (E-j.val)+(rightFreq k).val at he
    rw [ite_eq_left (by omega),show (E-(rightFreq k).val)/2=orderOf j.val (E-j.val) by omega,Int.shiftLeft_eq,pow_mul]
    rfl

structure BankArray (t : RadialInput) (s : Array ℤ) (cut : ℕ) where
  words : Array (ℕ → ℤ)
  modes : (k : Fin 97) → PhysicalMode t s k cut
  correct : ∀ k : Fin 97, fetchMode words k.val=(modes k).word

def BankArray.columns {t : RadialInput} {s : Array ℤ} {cut : ℕ} (a : BankArray t s cut)
    (w : Array ℤ) (hw : ∀ E<2*cut, w[E]?.getD 0=bankColumn a.words E) : EnergyColumns t s cut where
  words := w
  correct D E h := by
    rw [hw E (by omega),bankColumn_eq,show (fun k : Fin 97 => fetchMode a.words k.val)=(fun k => (a.modes k).word)
          from funext a.correct]
    exact combinedColumn_correct t s a.modes h

end Grothendieck.Harmonic
