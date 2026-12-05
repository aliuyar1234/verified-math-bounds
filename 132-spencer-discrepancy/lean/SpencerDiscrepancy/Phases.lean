import SpencerDiscrepancy.InitialPotential
import SpencerDiscrepancy.FaceDescent
import SpencerDiscrepancy.Endgame
import SpencerDiscrepancy.WallData.A
import SpencerDiscrepancy.WallData.B
import SpencerDiscrepancy.TerminalData.A
import SpencerDiscrepancy.TerminalData.B

/-! Composition of the heat, face and rounding bounds at the two certified parameter choices. -/

namespace SpencerDiscrepancy

open Face Profile Initial
open scoped BigOperators

noncomputable section

private theorem combine {p : Profile.Data} (hp : Valid p) (hBV : budget p < V p)
    {n : ℕ} (hn : 24 ≤ n) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    (s₀ s₁ offset D J : ℝ) (hs₀ : 2 ≤ s₀) (h₁ : s₁ ≤ 20) (hs : s₀ ≤ s₁)
    (hstart : s₁ ≤ 1+q*n) (hd : 0 < Clock.clock s₁ s₀)
    (hoff : V p/Real.sqrt (s₁-1)-D ≤ offset)
    (hinit : ∃ x ∈ cube n, residual x=1+q*n ∧
      Dual.potential (regularizer p) (scores A x) (q*n) ≤ Real.sqrt n*(477/200+J))
    (hfinish : ∀ x ∈ cube n, residual x=s₀ →
      HasSigning A (Dual.potential (regularizer p) (scores A x) (Clock.clock s₁ s₀)-offset)) :
    HasSigning A (Real.sqrt n*(477/200+J)+D-V p/Real.sqrt (q*n)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x₀,hcube,hres,hP⟩ := hinit
  obtain ⟨x₁,hcube₁,he₁,hced⟩ := ordinary hp hBV A hA x₀ hcube (hs₀.trans hs) (by rwa [hres])
  obtain ⟨x,hx,he,hcl⟩ := terminal_clock hp hBV A hA x₁ hcube₁ hs₀ h₁ hs he₁ hd
  apply (hfinish x hx he).mono
  simp only [scorePotential,hres,add_sub_cancel_left] at hced
  linarith only [hced,hcl,hoff,hP]

private theorem root_eq {n : ℕ} :
    Real.sqrt (q*n)=(9/10)*Real.sqrt n := by
  rw [Real.sqrt_mul (by norm_num [q])]
  norm_num [q,Real.sqrt_div]

theorem branchA {n : ℕ} (hn : 24 ≤ n) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    HasSigning A (Envelope.phaseA (1/Real.sqrt n)*Real.sqrt n) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hc : Clock.clock (18161/1000) (5855/1000)=TerminalData.A.clock := Clock.branchA
  have hv : V Profile.A = 31/10 := by norm_num [V,Profile.A,Profile.S,Cells.A.params]
  have hb : budget Profile.A < V Profile.A := by norm_num [budget,V,Profile.A,Profile.S,Cells.A.params]
  have h := combine Profile.validA hb hn A hA (5855/1000) (18161/1000) TerminalData.A.offset
    (213/1000) (Heat.eval Heat.termsA (var n) 0) (by norm_num) (by norm_num) (by norm_num)
    (by unfold q; linarith) (by rw [hc]; norm_num [TerminalData.A.clock]) TerminalData.A.offset_bound
    (initial_potential Profile.validA Heat.termsA Initial.validA WallData.A.majorant hn A hA)
    (fun x hx he ↦ by
      rw [hc]
      exact terminal_signing Profile.validA A hA x hx (1491/1000) TerminalData.A.clock
        TerminalData.A.residual TerminalData.A.offset (by norm_num [TerminalData.A.clock])
        (by change Face.residual x = _; rw [he]; norm_num [TerminalData.A.residual])
        MomentData.A.temperatures MomentData.A.costs (fun i ↦ by fin_cases i <;> norm_num [MomentData.A.temperatures])
        MomentData.A.mean_le (fun i _ _ ↦ MomentData.A.moments i) (fun _ ↦ TerminalData.A.terminal))
  apply h.mono
  rw [Heat.centerA,var_eq (by omega),root_eq,hv]
  unfold Envelope.phaseA
  apply le_of_eq
  field_simp

theorem branchB {n : ℕ} (hn : 24 ≤ n) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    HasSigning A (Envelope.phaseB (1/Real.sqrt n)*Real.sqrt n) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hc : Clock.clock (15216/1000) (5628/1000)=TerminalData.B.clock := Clock.branchB
  have hv : V Profile.B = 137/50 := by norm_num [V,Profile.B,Profile.S,Cells.B.params]
  have hb : budget Profile.B < V Profile.B := by norm_num [budget,V,Profile.B,Profile.S,Cells.B.params]
  have h := combine Profile.validB hb hn A hA (5628/1000) (15216/1000) TerminalData.B.offset
    (-7/1000) (Heat.eval Heat.termsB (var n) 0) (by norm_num) (by norm_num) (by norm_num)
    (by unfold q; linarith) (by rw [hc]; norm_num [TerminalData.B.clock]) (by convert TerminalData.B.offset_bound using 1 <;> norm_num)
    (initial_potential Profile.validB Heat.termsB Initial.validB WallData.B.majorant hn A hA)
    (fun x hx he ↦ by
      rw [hc]
      exact terminal_signing Profile.validB A hA x hx (1337/1000) TerminalData.B.clock
        TerminalData.B.residual TerminalData.B.offset (by norm_num [TerminalData.B.clock])
        (by change Face.residual x = _; rw [he]; norm_num [TerminalData.B.residual])
        MomentData.B.temperatures MomentData.B.costs (fun i ↦ by fin_cases i <;> norm_num [MomentData.B.temperatures])
        MomentData.B.mean_le (fun i _ _ ↦ MomentData.B.moments i) (fun _ ↦ TerminalData.B.terminal))
  apply h.mono
  rw [Heat.centerB,var_eq (by omega),root_eq,hv]
  unfold Envelope.phaseB
  apply le_of_eq
  field_simp
  ring

/-- The extra digits supply a uniform strict margin below the six-decimal headline. -/
theorem signed_bounds (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    HasSigning A ((2833770984 / 1000000000 : ℝ) * Real.sqrt n) ∧
    HasSigning A ((2833183 / 1000000 : ℝ) * Real.sqrt n + 213 / 1000) :=
  signing_of_phase_bounds n hn A hA (fun h ↦ ⟨branchA h A hA, branchB h A hA⟩)

end
end SpencerDiscrepancy
