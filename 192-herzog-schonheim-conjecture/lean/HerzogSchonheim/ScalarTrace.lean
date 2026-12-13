module

public import HerzogSchonheim.ProjectionTrace
public import HerzogSchonheim.SpectralSlice
public import HerzogSchonheim.TraceArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The trace of an involution on a spectral component -/

public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {P Z Y A : Matrix I I ℝ}

theorem scalar_or_triple {b : ℕ} {x : ℝ} (T : Matrix I I ℤ) (hT : A = T.map (algebraMap ℤ ℝ))
    (hr : A.charpoly.IsRoot x) (hP : P * P = P) (hZ : Z * Z = 1) (hY : Y * Y = 1)
    (hx : P * A = x • P) (hpz : P * Z = Z * P) (hpy : P * Y = Y * P)
    (hyz : Y * Z = Z * Y) (hya : Y * A = A * Y)
    (ht : (P * A).trace = 3^b * (P * Z).trace)
    (ht' : (P * Y).trace = (P * Z).trace)
    (hq : let Q := (1/2:ℝ) • (P - P * Y)
          (Q * A).trace = 3^b * (Q * Z).trace) :
    (∃ i : ℤ, (P * Z).trace = 3*i) ∨ (P * Z = P ∨ P * Z = -P) := by
  obtain ⟨⟨d,hd⟩,hz⟩ := projection hP
  by_cases hd0 : d = 0
  · rw [hd0,Nat.cast_zero] at hd
    exact .inr (.inl (by rw [hz hd,zero_mul]))
  let Q := (1/2:ℝ) • (P - P * Y)
  obtain ⟨hQ,he⟩ := minus_part hP hY hpy
  obtain ⟨⟨a,ha⟩,_⟩ := projection hQ
  obtain ⟨t,htt,hl,hu,h1,h2⟩ := involution_trace hP hZ hpz
  have hqz : Q * Z = Z * Q := by
    unfold Q
    rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_assoc P Y Z,hyz,
      ← mul_assoc P Z Y,hpz,mul_assoc]
  have hqa : Q * A = x • Q := by
    unfold Q
    rw [smul_mul_assoc,sub_mul,mul_assoc P Y A,hya,← mul_assoc,hx,smul_mul_assoc,
      ← smul_sub,smul_comm]
  obtain ⟨u,hu',_⟩ := involution_trace hQ hZ hqz
  rw [hx,trace_smul,smul_eq_mul,hd,htt] at ht
  change (Q * A).trace = 3^b * (Q * Z).trace at hq
  rw [hqa,trace_smul,smul_eq_mul,show Q.trace = a from ha,show (Q * Z).trace = u from hu'] at hq
  rw [ha,hd,ht',htt] at he
  rw [hd] at hl hu h1 h2
  obtain ⟨k,rfl⟩ := rational_root T (hT ▸ hr) (Int.ofNat_ne_zero.mpr hd0)
    (t := 3^b*t) (by push_cast;exact ht)
  rcases scalar_or_multiple (Nat.pos_of_ne_zero hd0) ht hq (by linarith) hl hu with
    ⟨i,hi⟩ | he | he
  · exact .inl ⟨i,by rw [htt,hi];push_cast;rfl⟩
  · exact .inr (.inl (h1 he))
  exact .inr (.inr (h2 he))

end HerzogSchonheim.Involution
