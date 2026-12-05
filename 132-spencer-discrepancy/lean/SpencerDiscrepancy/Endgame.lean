import SpencerDiscrepancy.Signed
import SpencerDiscrepancy.Rounding
import SpencerDiscrepancy.Terminal
import SpencerDiscrepancy.MomentExtension

/-! Rounding a point at either published terminal clock into an actual full signing. -/

namespace SpencerDiscrepancy

open Face Profile Finset

noncomputable section

private theorem abs_mean (η : ℝ)
    (hmean : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Moments.num η x ≤ Moments.den η x)
    {x : ℝ} (hx : |x| ≤ 1) : |Moments.mean η x| ≤ 1 := by
  have H (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : |Moments.mean η z| ≤ 1 := by
    unfold Moments.mean
    have hnum : 0 ≤ Moments.num η z := by unfold Moments.num; positivity
    rw [abs_of_nonneg (div_nonneg hnum (Moments.den_pos _ _).le),div_le_one (Moments.den_pos _ _)]
    exact hmean z hz hz'
  rcases le_total 0 x with h | h
  · exact H x h (abs_le.mp hx).2
  · simpa [Moments.mean_odd] using H (-x) (by linarith) (by linarith [(abs_le.mp hx).1])

theorem terminal_signing {p : Profile.Data} (hp : Valid p) {n : ℕ} [Nonempty (Fin n)]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (hx : x ∈ cube n)
    (η d s offset : ℝ) (hd : 0 < d) (hs : (n:ℝ)-energy x=s)
    (temp cost : Fin 17 → ℝ) (htemp : ∀ i, 0 < temp i)
    (hmean : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Moments.num η a ≤ Moments.den η a)
    (hmgf : ∀ i a b, |a| ≤ 1 → |b| ≤ 1 → Moments.moment η a (temp i*b) ≤ Real.exp (cost i*(1-a^2)))
    (hprice : ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ i, Terminal.price p d offset s (cost i) (temp i) q) :
    HasSigning A (Dual.potential (regularizer p) (scores A x) d - offset) := by
  classical
  let u j := Moments.mean η (x j)
  let Δ (i : Rows n) (e : Fin n → Bool) := ∑ j : Fin n, row A i j*(sign (e j)-x j)
  let pay (q : ℝ) := regularizer p (d*q)/Real.sqrt d
  have hu j : |u j| ≤ 1 := abs_mean η hmean (hx j)
  have hc : Continuous (Dual.primal (regularizer p) (scores A x) d) := by
    have hf := regularizer_continuous hp
    unfold Dual.primal
    fun_prop
  have hP (q : Rows n → ℝ) (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i=1) :
      ∑ i, (q i*scores A x i+pay (q i)) ≤ Dual.potential (regularizer p) (scores A x) d :=
    le_csSup ((Dual.simplex_compact.image hc).bddAbove) (Set.mem_image_of_mem _ (show q ∈ Dual.simplex _ from ⟨hq,h1⟩))
  have hrow (i : Rows n) (k : Fin 17) :
      ∑ e, prob u e * Real.exp (temp k*Δ i e) ≤ Real.exp (s*cost k) := by
    have hres : ∑ j, (1-x j^2) = s := by simpa [sum_sub_distrib,energy] using hs
    have h := Moments.row_mgf_of_unit η (temp k) (cost k) x (row A i) hx (row_abs hA i) hu (hmgf k)
    simpa [hres,mul_comm (cost k) s] using h
  obtain ⟨e,he⟩ := rounding_from_prices (prob u) (prob_nonneg hu) (sum_prob _) (scores A x) Δ pay
    (by simp [pay,regularizer_zero hp]) (Dual.potential (regularizer p) (scores A x) d) (-offset) hP
    (fun i q hq hq' ↦ by
      obtain ⟨k,hk⟩ := hprice q hq hq'
      refine ⟨temp k,s*cost k,htemp k,hrow i k,?_⟩
      unfold Terminal.price at hk
      rw [← div_div,le_div_iff₀ hq] at hk
      dsimp [pay]
      linarith)
  apply signing_of_signed e
  intro i
  have heq : scores A (fun j ↦ sign (e j)) i = scores A x i + Δ i e := by
    simp only [scores,dot,Δ,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simpa only [heq,sub_eq_add_neg] using he i

end
end SpencerDiscrepancy
