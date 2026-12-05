import Grothendieck.AngularComposition
import Grothendieck.ModeGeometry

open Polynomial Finset
open scoped Polynomial
namespace Grothendieck.Harmonic

private theorem cellEnergy_small (k : Fin 97) (s : Array ℤ) (L R : Fin 96 → ℕ) (u m v h : ℕ) :
    quantizedEnergy (cellNumerator s k L R u v) u m v h<2^200 := by
  let w := projectionWord (u+1) s k L R v
  have hh := quantizedEnergy_small w u u m v h
  have he : getDigit productRadix productBias w u=cellNumerator s k L R u v :=
    projectionWord_digit (u+1) s k L R v ⟨u,Nat.lt_succ_self _⟩
  rw [he] at hh
  unfold tickRadix at hh
  exact_mod_cast hh

private theorem tickSum_le (t : RadialInput) (s : Array ℤ) (D E : ℕ) :
    tickSum t s D E≤97*2^200 := by
  have tk (k : Fin 97) : tickMode t s k D E≤2^200 := by
    unfold tickMode
    cases splits D (mode k) with
    | none => exact Nat.zero_le _
    | some i =>
      cases splits E (1-mode k) with
      | none => exact Nat.zero_le _
      | some j =>
        dsimp only
        split
        · exact (cellEnergy_small ..).le
        · exact Nat.zero_le _
  exact (sum_le_sum (s:=univ) (fun k _ => tk k)).trans_eq (by simp)

theorem angularCenter_size (t : RadialInput) (s : Array ℤ) {p q : ℚ} (hp : 0≤p ∧ p≤1)
    (hq : 0≤q ∧ q≤1) (neg : Bool) {n : ℕ} (hn : n≤1219) :
    |angularCenter t s p q neg n|≤2^230/(energyGrid:ℚ) := by
  let M : ℚ := 97*2^200/energyGrid
  have he (d e : ℕ) : |preCoefficient p q neg n d e*((tickSum t s d e:ℚ)/energyGrid)|≤M := by
    have hpos : (0:ℚ)≤(tickSum t s d e:ℚ)/energyGrid := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_mul,abs_of_nonneg hpos]
    apply (mul_le_of_le_one_left hpos (preCoefficient_abs hp hq neg d e n)).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast tickSum_le t s d e
  unfold angularCenter
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d∈range (n+1),∑ _e∈range (n+1),M :=
      sum_le_sum fun d _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => he d e)
    _ = ((n:ℚ)+1)*(((n:ℚ)+1)*M) := by simp
    _ ≤ 1220*(1220*M) := by
      have hh : (n:ℚ)+1≤1220 := by exact_mod_cast (show n+1≤1220 by omega)
      have hm : 0≤M := by dsimp [M]; positivity
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right hh hm) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [M,energyGrid]

def angularBits (den N : ℕ) := (den.log2+1)*N+232

theorem packedAngular_coeff (t : RadialInput) (s : Array ℤ) {p q : ℚ} (hp : 0≤p ∧ p≤1)
    (hq : 0≤q ∧ q≤1) (neg : Bool) (P Q : ℤ[X]) {den N : ℕ} (hd : 0<den) (hN : N≤1219)
    (hP : P.map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre p false)
    (hQ : Q.map (Int.castRingHom ℚ)=C (den:ℚ)*rationalPre q neg) (n : Fin (N+1)) :
    let V := angularPolynomial P Q den N (tickSum t s)
    let B : ℤ := 2^(angularBits den N)
    let b : ℤ := 2^(angularBits den N-1)
    let word := (V.eval B+offset B b (N+1))%B^(N+1)
    (getDigit B b word n.val:ℚ)/((den:ℚ)^N*energyGrid)=angularCenter t s p q neg n.val := by
  intro V B b word
  have hrad : B=2*b := by
    change 2^(angularBits den N)=2*2^(angularBits den N-1)
    rw [← pow_succ',Nat.sub_add_cancel (by unfold angularBits; omega)]
  have he (j : ℕ) (hj : j<N+1) : 0≤V.coeff j+b ∧ V.coeff j+b<B := by
    have hh := angularPolynomial_coeff t s p q neg P Q (n:=j) (by omega : j≤N) hP hQ
    have hg : (0:ℚ)<energyGrid := by norm_num [energyGrid]
    have hz : (0:ℚ)≤(den:ℚ)^N*energyGrid := by positivity
    have hq' : |((V.coeff j:ℤ):ℚ)|≤(den:ℚ)^N*2^230 := by
      change |((angularPolynomial ..).coeff j:ℚ)|≤_
      rw [hh,abs_mul,abs_of_nonneg hz]
      apply (mul_le_mul_of_nonneg_left (angularCenter_size t s hp hq neg (by omega : j≤1219)) hz).trans_eq
      field_simp
    have hi : |V.coeff j|≤(den:ℤ)^N*2^230 := by exact_mod_cast hq'
    have hpow := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=den))) N
    rw [← pow_mul] at hpow
    have hp' : (den:ℤ)^N≤2^((den.log2+1)*N) := by exact_mod_cast hpow
    have hh' : (den:ℤ)^N*2^230<b := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp' (by positivity))
      change _<2^(angularBits den N-1)
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by unfold angularBits; omega)
    rw [abs_le] at hi
    omega
  rw [show getDigit B b word n.val=V.coeff n.val from packedPolynomial_digit _ _ (by dsimp [B]; positivity) _ _ he n]
  rw [show ((V.coeff n.val:ℤ):ℚ)=_ from angularPolynomial_coeff t s p q neg P Q (by have := n.isLt; omega : n.val≤N) hP hQ]
  have hg : (energyGrid:ℚ)≠0 := by norm_num [energyGrid]
  have hden : ((den:ℚ)^N)≠0 := by positivity
  exact mul_div_cancel_left₀ _ (mul_ne_zero hden hg)

end Grothendieck.Harmonic
