import Grothendieck.ModularSeries

namespace Grothendieck.Harmonic

def lowBits (mask : ℕ) : ℤ → ℤ
  | .ofNat n => ((n &&& mask:ℕ):ℤ)
  | .negSucc n => ((mask-(n &&& mask):ℕ):ℤ)

theorem lowBits_eq (bits : ℕ) (x : ℤ) : lowBits (2^bits-1) x=x%(2:ℤ)^bits := by
  let M := (2:ℕ)^bits
  have hm : 0<M := Nat.two_pow_pos _
  have hx : (2:ℤ)^bits=(M:ℤ) := by simp [M]
  rw [hx]
  cases x with
  | ofNat n => simp only [lowBits,Nat.and_two_pow_sub_one_eq_mod,Int.natCast_emod,Int.ofNat_eq_natCast,M]
  | negSucc n =>
    simp only [lowBits,Nat.and_two_pow_sub_one_eq_mod,Int.negSucc_emod_ofNat]
    have hn : n%M<M := Nat.mod_lt _ hm
    change (↑(M-1-n%M):ℤ)=Int.subNatNat M (n%M+1)
    rw [Int.subNatNat_eq_coe]
    omega

def binaryHorner (mask : ℕ) (step : ℤ → ℤ) (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,d => lowBits mask (c d+step (binaryHorner mask step c n (d+1)))

theorem binaryHorner_eq (bits : ℕ) (step : ℤ → ℤ) (c : ℕ → ℤ) (n d : ℕ) :
    binaryHorner (2^bits-1) step c n d=hornerMod (2^bits) step c n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [binaryHorner,hornerMod,lowBits_eq,ih]

end Grothendieck.Harmonic
