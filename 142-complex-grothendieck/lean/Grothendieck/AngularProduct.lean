import Grothendieck.AngularLookup
import Grothendieck.EnergyGrid

open Finset
namespace Grothendieck.Harmonic

def productRadix : ℤ := 2^320
def productBias : ℤ := 2^319

def projectionWord (N : ℕ) (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ) (v : ℕ) : ℤ :=
  matrixWord productRadix (fun i j : Fin 96 => field s i.val j.val k.val)
    (fun (u : Fin N) i => Radial.columnDigit (left i) u.val) (fun j => Radial.columnDigit (right j) v)
    +offset productRadix productBias N

private theorem abs_digit (word u : ℕ) : |Radial.columnDigit word u|≤(2:ℤ)^115 := by
  let t := (word >>> (Radial.digitBits*u)) % 2^Radial.digitBits
  have hh : t<2^116 := Nat.mod_lt _ (by decide)
  change |(t:ℤ)-2^115|≤2^115
  rw [abs_le]
  norm_num at hh ⊢
  omega

set_option exponentiation.threshold 512 in
theorem projectionWord_digit (N : ℕ) (s : Array ℤ) (k : Fin 97) (left right : Fin 96 → ℕ) (v : ℕ)
    (u : Fin N) :
    getDigit productRadix productBias (projectionWord N s k left right v) u.val=cellNumerator s k left right u.val v := by
  let F (i j : Fin 96) := field s i.val j.val k.val
  let L (w : Fin N) (i : Fin 96) := Radial.columnDigit (left i) w.val
  let R (j : Fin 96) := Radial.columnDigit (right j) v
  have hm (w : Fin N) : |matrixDigit F L R w|≤(96*2^115)*2^55*(96*2^115) := by
    have hh := matrixDigit_bound F L R bias (fun i j => by simpa [F,field_eq] using abs_lookup directionTable s i.val j.val k.val) w
    have hs (f : Fin 96 → ℤ) (h : ∀ i, |f i|≤2^115) : ∑ i, |f i|≤96*2^115 :=
      (Finset.sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq (by simp)
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hs _ (fun i => abs_digit _ _)) (by decide : (0:ℤ)≤bias))
      (hs _ (fun j => abs_digit _ _)) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by decide))
  have hb (w : Fin N) : 0≤matrixDigit F L R w+productBias ∧ matrixDigit F L R w+productBias<productRadix := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hm w)
    norm_num [productBias,productRadix] at hl hu ⊢
    omega
  rw [show projectionWord N s k left right v=matrixWord productRadix F L R+offset productRadix productBias N from rfl,
    matrixWord_digit (by decide : (0:ℤ)<productRadix) F L R hb u]
  simp only [matrixDigit,L,F,R,field_eq,cellNumerator]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Grothendieck.Harmonic
