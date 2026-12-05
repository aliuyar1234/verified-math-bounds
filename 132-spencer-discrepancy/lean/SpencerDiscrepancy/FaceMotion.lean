import SpencerDiscrepancy.ProfileSupport
import SpencerDiscrepancy.Signed

/-! A feasible two-sided motion paid for by the paired spectral bound. -/

namespace SpencerDiscrepancy.Face

open Profile Filter Topology Finset Module
open scoped RealInnerProductSpace

noncomputable section

def scorePotential {n : ℕ} (p : Profile.Data) (A : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (d C : ℝ) := Dual.potential (regularizer p) (scores A x) d - C/Real.sqrt d

theorem motion {p : Profile.Data} (hp : Valid p) {n : ℕ} [Nonempty (Fin n)]
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (hx : x ∈ cube n)
    (d α C ε : ℝ) (hd : 0 < d) (hε : 0 < ε)
    (hfree : 2 ≤ (free x).card) (hclock : d ≤ ((free x).card - 1 : ℝ))
    (hBV : budget p < V p)
    (hbudget : ∀ S : ℝ, 0 < S →
      min (((free x).card : ℝ)/((free x).card-1)*S) ((free x).card*V p) ≤ α*(S+C)) :
    ∃ u : Fin n → ℝ, dot x u=0 ∧ energy u=1 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), move x u t ∈ cube n) ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        scorePotential p A (move x u t) (d-α*t^2) C +
        scorePotential p A (move x u (-t)) (d-α*t^2) C -
          2*scorePotential p A x d C ≤ ε*t^2 := by
  classical
  let J := free x
  let k := J.card
  let l := k-1
  have hl : 0 < l := by dsimp [l,k,J]; omega
  have hkl : k=l+1 := by dsimp [l,k,J]; omega
  have hlcast : (l:ℝ) = (k:ℝ)-1 := by dsimp [l]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hn : l < Fintype.card (Fin n) := by
    have hh := Finset.card_le_univ J
    change k ≤ Fintype.card (Fin n) at hh
    omega
  let W := (constraints J x A ∅).ker
  have hdim : l ≤ finrank ℝ W := by
    have hh := dimension J x A ∅
    simp only [card_empty,zero_add] at hh
    change k ≤ 1+finrank ℝ W at hh
    omega
  let y := scores A x
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  obtain ⟨lam,hlam,hmass,heq⟩ := potential_eq_conjugate hp y hd
  let v (i : Rows n) := (lam-y i)/r
  let z i := inverseSlope p hp (v i)
  let b i := 2*z i*v i-regularizer p (z i)
  have hv i : 0 < v i := div_pos (sub_pos.mpr (hlam i)) hr
  choose w hw ha hsupp using fun i ↦ conjugate_supported hp (hv i)
  have cap (i : Rows n) (ρ : ℝ) (hρ : 0 < ρ) :
      min (w i) ρ ≤ (1-mix (budget p) (V p) (Z p) ρ)*b i + mix (budget p) (V p) (Z p) ρ*ρ*z i :=
    atom_cap hp (ha i) hρ
  have hb (i : Rows n) : 0 < b i := by
    have h := cap i (budget p) hp.budget_pos
    simp [mix] at h
    rcases h with h | h
    · exact (hw i).trans_le h
    · exact hp.budget_pos.trans_le h
  let S := ∑ i, b i
  have hS : 0 < S := sum_pos (fun i _ ↦ hb i) univ_nonempty
  have hmass' : (∑ i : Fin n, (z (i,true)+z (i,false))) ≤ (l:ℝ) := by
    rw [← signed_sum,show (∑ i, z i)=d from hmass,hlcast]
    exact hclock
  have hlimit : min ((k:ℝ)/l*(∑ i : Fin n, (b (i,true)+b (i,false)))) (k*V p) ≤ α*(S+C) := by
    rw [← signed_sum,hlcast]; exact hbudget S hS
  obtain ⟨dir,hunit,hcost⟩ := paired_direction W (fun i ↦ restrictTo J (A i))
    (fun i ↦ w (i,true)) (fun i ↦ w (i,false)) (fun i ↦ b (i,true)) (fun i ↦ b (i,false))
    (fun i ↦ z (i,true)) (fun i ↦ z (i,false)) (budget p) (V p) (Z p) k l hl hdim hn
    (fun i ↦ hw (i,true)) (fun i ↦ hw (i,false)) (by rw [← signed_sum]; exact hS)
    (fun i ↦ restrict_norm (hA i) J) hp.cap_pos hBV hp.tail_gt_one
    hmass' (fun i ρ ↦ cap (i,true) ρ) (fun i ρ ↦ cap (i,false) ρ) _ hlimit
  let u := extend J dir.val
  let U := scores A u
  have hpaid : ∑ i, w i*(U i)^2 ≤ α*(S+C) := by
    rw [signed_sum]
    calc _ = ∑ i, (w (i,true)+w (i,false))*⟪restrictTo J (A i),dir.val⟫^2 := by
           apply sum_congr rfl
           intro i _
           change w _*(scores A u (i,true))^2 + w _*(scores A u (i,false))^2 = _
           rw [(scores_pair _ _ _).1,(scores_pair _ _ _).2,neg_sq,dot_extend]
           ring
         _ ≤ _ := hcost
  refine ⟨u,(tangent dir).1,?_,locally_feasible hx dir.val,?_⟩
  · rw [energy_extend]
    change ‖dir‖^2=1; rw [hunit]; norm_num
  let N := ∑ i, (U i)^2
  have hN : 0 ≤ N := sum_nonneg fun _ _ ↦ sq_nonneg _
  let η := ε*r^3/(4*(N+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have herr : η*N ≤ ε*r^3/4 := by
    have hh : η*(4*(N+1))=ε*r^3 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hdif := Dual.potential_second_difference (regularizer p) (conjugate p hp) y U
    (fun i ↦ -z i) (fun i ↦ w i+η) d α lam (ε/8) hd (by linarith) hlam
    (fun _ _ ↦ conjugate_bound hp) heq (fun i ↦ hsupp i η hη)
  have hc : Dual.UpperSupport (fun _ ↦ -C) (0/r) 0 0 := by simp [Dual.UpperSupport]
  have hcor := Dual.scalar_second_difference (fun _ ↦ -C) d α 0 0 0 0 (ε/8) hd (by linarith) hc
  have hs : ∑ i, (α*(conjugate p hp (v i)+v i*(-z i))+(w i+η)*(U i)^2) =
      -α*S + (∑ i, w i*(U i)^2) + η*N := by
    dsimp [S,N]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [b,z,conjugate]; ring
  have hmain : ((-α*S + (∑ i, w i*(U i)^2) + η*N)/(2*r^3)+ε/8) +
      ((α*(-C))/(2*r^3)+ε/8) ≤ ε/2 := by
    have hden : 0 < 2*r^3 := by positivity
    have hlim : (-α*S + (∑ i, w i*(U i)^2) + η*N + α*(-C))/(2*r^3) ≤ ε/4 := by
      rw [div_le_iff₀ hden]; nlinarith only [herr,hpaid,mul_nonneg hε.le (pow_nonneg hr.le 3)]
    linarith only [hlim, show ((-α*S + (∑ i, w i*(U i)^2) + η*N + α*(-C))/(2*r^3)) =
      (-α*S + (∑ i, w i*(U i)^2) + η*N)/(2*r^3)+α*(-C)/(2*r^3) by ring]
  filter_upwards [hdif,hcor] with t h₁ h₂
  dsimp only at h₁ h₂
  change _ ≤ t^2*((∑ i, (α*(conjugate p hp (v i)+v i*(-z i))+(w i+η)*(U i)^2))/(2*r^3)+ε/8) at h₁
  rw [hs] at h₁
  have hy₁ : scores A (move x u t) = fun i ↦ y i+t*U i := funext fun i ↦ dot_move _ _ _ _
  have hy₂ : scores A (move x u (-t)) = fun i ↦ y i-t*U i := by
    funext i; simp [scores,move,y,U,dot_move,sub_eq_add_neg]
  unfold scorePotential
  rw [hy₁,hy₂]
  simp only [mul_zero,add_zero,zero_mul] at h₂
  have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg t)
  dsimp only [y,r] at h₁ hmul ⊢
  linear_combination 2*h₁ + 2*h₂ + 2*hmul

end
end SpencerDiscrepancy.Face
