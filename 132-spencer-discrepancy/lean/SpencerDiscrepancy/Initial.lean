import SpencerDiscrepancy.HeatPath
import SpencerDiscrepancy.Signed
import SpencerDiscrepancy.Descent
import SpencerDiscrepancy.Wall

/-! Compact descent for the even heat polynomial, with the wall directions removed. -/

namespace SpencerDiscrepancy.Initial

open Heat Face Set Filter Topology Finset Module
open scoped RealInnerProductSpace

noncomputable section

def q : ℝ := 81/100
def hit : ℝ := 9/10000
def targetEnergy (n : ℕ) : ℝ := n-1-q*n
def rate (n : ℕ) : ℝ := (q+1/n)/(q-hit)
def var (n : ℕ) := rate n * targetEnergy n / n

structure ValidHeat (P : List Heat.Term) : Prop where
  equation : ∀ v y, 2*Heat.eval (dt P) v y = Heat.eval (dy (dy P)) v y
  curvature : ∀ {v}, 0 ≤ v → ∀ y, 0 ≤ Heat.eval (dy (dy P)) v y
  minimum : ∀ y, Heat.eval P 0 0 ≤ Heat.eval P 0 y
  baseline : ∀ {v}, 0 ≤ v → ∀ y, Heat.eval P 0 y ≤ Heat.eval P v y
  symmetric : ∀ v y, Heat.eval P v (-y)=Heat.eval P v y
  center_mono : MonotoneOn (fun v ↦ Heat.eval P v 0) (Ici 0)
  gap : 0 < Heat.eval P 0 wall - Heat.eval P 0 0
  wall_budget : Heat.eval P (Envelope.variance 0) 0 - Heat.eval P 0 0 <
    hit*(Heat.eval P 0 wall - Heat.eval P 0 0)

theorem validA : ValidHeat termsA := by
  refine ⟨heatA,curvatureA,minimumA,baselineA,symmetricA,?_,?_,wall_budgetA⟩
  · intro x hx y _ hxy
    change Heat.eval termsA x 0 ≤ Heat.eval termsA y 0
    rw [centerA,centerA]
    unfold Envelope.centerA
    dsimp only
    have hx' : 0 ≤ x := hx
    gcongr
  · norm_num [termsA,Heat.eval,evalTerm,wall]

theorem validB : ValidHeat termsB := by
  refine ⟨heatB,curvatureB,minimumB,baselineB,symmetricB,?_,?_,wall_budgetB⟩
  · intro x hx y _ hxy
    change Heat.eval termsB x 0 ≤ Heat.eval termsB y 0
    rw [centerB,centerB]
    unfold Envelope.centerB
    dsimp only
    have hx' : 0 ≤ x := hx
    gcongr
  · norm_num [termsB,Heat.eval,evalTerm,wall]

theorem var_eq {n : ℕ} (hn : 0 < n) :
    var n = Envelope.variance (1/Real.sqrt n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold var rate targetEnergy Envelope.variance q hit
  rw [div_pow,one_pow,Real.sq_sqrt hn'.le]
  field_simp
  ring

private theorem ratio {n k w dim : ℕ} (hn : 0 < n)
    (hk : 1+q*n ≤ (k:ℝ)) (hw : (w:ℝ) ≤ hit*n)
    (hd : k ≤ w+1+dim) :
    0 < dim ∧ (k:ℝ) ≤ (dim:ℝ)*rate n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqr : (rate n)*((q-hit)*n) = q*n+1 := by unfold rate q hit; field_simp
  have hr : 1 ≤ rate n := by
    unfold rate
    rw [le_div_iff₀ (by norm_num [q,hit])]
    linarith [one_div_pos.mpr hn',show 0<hit by norm_num [hit]]
  have hd' : (k : ℝ) ≤ (w:ℝ)+1+dim := by exact_mod_cast hd
  have hh : 0 < (q-hit)*n := mul_pos (by norm_num [q,hit]) hn'
  constructor
  · have : (0 : ℝ) < dim := by linarith
    exact_mod_cast this
  · have h₁ := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hk)
    have h₂ := mul_le_mul_of_nonneg_left (show (k:ℝ)-1-hit*n ≤ dim by linarith) (zero_le_one.trans hr)
    linarith only [h₁,h₂,hqr]

theorem near_nonzero {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ t, 0 < t ∧ p t := by
  have h' := h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩ := (hpos.and h').exists
  exact ⟨t,ht,hp⟩

theorem initial_point (P : List Heat.Term) (hP : ValidHeat P) {n : ℕ} (hn : 24 ≤ n)
    (A : Fin n → Fin n → ℝ) :
    (∀ i j, |A i j| ≤ 1) → ∃ x ∈ cube n, energy x=targetEnergy n ∧
      (∀ i, |dot (A i) x/Real.sqrt n| ≤ wall) ∧
      ∑ i, Heat.eval P 0 (dot (A i) x/Real.sqrt n) ≤ n*Heat.eval P (var n) 0 := by
  classical
  intro hA
  have hn' : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n : ℝ) := by linarith
  have hR := Real.sqrt_pos.mpr hN
  have hE : 0 ≤ targetEnergy n := by unfold targetEnergy q; linarith
  have hRate : 0 < rate n := by unfold rate; exact div_pos (add_pos (by norm_num [q]) (one_div_pos.mpr hN)) (by norm_num [q,hit])
  let y (x : Fin n → ℝ) (i : Fin n) := dot (A i) x / Real.sqrt n
  let v (x : Fin n → ℝ) := rate n*(targetEnergy n-energy x)/n
  let F (x : Fin n → ℝ) := ∑ i, Heat.eval P (v x) (y x i)
  let K := cube n ∩ {x | energy x ≤ targetEnergy n} ∩ {x | ∀ i, |y x i| ≤ wall}
  let L := K ∩ {x | energy x=targetEnergy n}
  have hwcont i : Continuous (fun x ↦ y x i) := (dot_continuous (A i)).div_const _
  have hvcont : Continuous v := (continuous_const.mul (continuous_const.sub energy_continuous)).div_const _
  have hF : Continuous F := by
    unfold F Heat.eval
    apply continuous_finsetSum
    intro i _
    suffices h : ∀ ms : List Term, Continuous (fun x ↦ (ms.map (fun m ↦ evalTerm m (v x) (y x i))).sum) from h P
    intro ms
    induction ms with
    | nil => exact continuous_const
    | cons m ms ih =>
      change Continuous (fun a ↦ evalTerm m (v a) (y a i)+(ms.map (fun m ↦ evalTerm m (v a) (y a i))).sum)
      apply Continuous.add _ ih
      unfold evalTerm
      fun_prop
  have hK : IsCompact K := by
    apply IsCompact.inter_right ((cube_compact n).inter_right (isClosed_le energy_continuous continuous_const))
    rw [show {x | ∀ i, |y x i| ≤ wall} = ⋂ i, {x | |y x i| ≤ wall} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (hwcont i).abs continuous_const
  have hL : IsCompact L := hK.inter_right (isClosed_eq energy_continuous continuous_const)
  have he0 : energy (0 : Fin n → ℝ)=0 := by simp [energy]
  have hy0 (i : Fin n) : y 0 i=0 := by simp [y,dot]
  have hk0 : (0 : Fin n → ℝ) ∈ K := ⟨⟨by simp [cube],by simpa [he0] using hE⟩,fun i ↦ by
    rw [hy0]; norm_num [wall]⟩
  have hF0 : F 0 = n*Heat.eval P (var n) 0 := by simp [F,hy0,v,he0,var]
  have hvn : 0 ≤ var n := div_nonneg (mul_nonneg hRate.le hE) hN.le
  have hupper : var n ≤ Envelope.variance 0 := by
    rw [var_eq (by omega),Envelope.variance,div_pow,one_pow,Real.sq_sqrt hN.le]
    unfold Envelope.variance
    have h := one_div_pos.mpr hN
    field_simp
    nlinarith
  let gap := Heat.eval P 0 wall-Heat.eval P 0 0
  let ε₀ := hit*gap - (Heat.eval P (Envelope.variance 0) 0-Heat.eval P 0 0)
  have hε₀ : 0 < ε₀ := sub_pos.mpr hP.wall_budget
  obtain ⟨x,hx,hvalue⟩ := compact_descent_of_comparison hK hL (fun _ hx ↦ hx.1) hk0 F energy
    hF.continuousOn energy_continuous.continuousOn (M := n)
    (fun x hx ↦ by simpa [he0] using energy_le hx.1.1) ε₀ hε₀ (by
      intro ε hε hsmall x hx hbudget hnot
      have hEx : energy x < targetEnergy n := lt_of_le_of_ne hx.1.2 (fun he ↦ hnot ⟨hx,he⟩)
      have hv : 0 ≤ v x := div_nonneg (mul_nonneg hRate.le (sub_nonneg.mpr hEx.le)) hN.le
      let H := univ.filter (fun i ↦ |y x i|=wall)
      let J := free x
      have hcost (i) : Heat.eval P 0 0+(if i ∈ H then gap else 0) ≤ Heat.eval P (v x) (y x i) := by
        apply le_trans _ (hP.baseline hv _)
        by_cases hi : i ∈ H
        · have hh := (mem_filter.mp hi).2
          rcases le_total 0 (y x i) with h | h
          · rw [abs_of_nonneg h] at hh
            simp [hi,gap,hh]
          · rw [abs_of_nonpos h] at hh
            have heq : y x i = -wall := by linarith
            simp [hi,gap,heq,hP.symmetric]
        · simpa [hi] using hP.minimum (y x i)
      have hsum : (n : ℝ)*Heat.eval P 0 0 + (H.card : ℝ)*gap ≤ F x := by
        simpa [F,sum_add_distrib] using sum_le_sum (s := univ) (fun i _ ↦ hcost i)
      have hH : (H.card : ℝ) ≤ hit*n := by
        apply le_of_mul_le_mul_right (a := gap) _ hP.gap
        rw [hF0,he0,mul_zero,sub_zero] at hbudget
        have hvc := hP.center_mono hvn (hvn.trans hupper) hupper
        have h₁ := mul_le_mul_of_nonneg_left hvc hN.le
        have h₂ := mul_le_mul_of_nonneg_left (energy_le hx.1.1) hε.le
        have h₃ := mul_le_mul_of_nonneg_right hsmall hN.le
        dsimp [ε₀] at h₃
        linarith only [hsum,hbudget,h₁,h₂,h₃]
      let W := (constraints J x A H).ker
      have hk : 1+q*n ≤ (J.card:ℝ) := by
        have hh := residual_le_free hx.1.1
        dsimp [targetEnergy] at hEx
        linarith
      obtain ⟨hd,hRatio⟩ := ratio (by omega : 0<n) hk hH (dimension J x A H)
      let w i := Heat.eval (dy (dy P)) (v x) (y x i)
      have hw i : 0 ≤ w i := hP.curvature hv _
      obtain ⟨dir,hunit,htrace⟩ := trace_direction W (fun i ↦ restrictTo J (A i)) w hw
        (fun i ↦ restrict_norm (hA i) J) hd (budget := rate n*(∑ i, w i))
        (by
          change (J.card:ℝ) ≤ (finrank ℝ W:ℝ)*rate n at hRatio
          linarith only [mul_le_mul_of_nonneg_right hRatio (sum_nonneg (s := univ) fun i _ ↦ hw i)])
      let u := extend J dir.val
      have htu := tangent dir
      have hEu : energy u=1 := by rw [energy_extend]; change ‖dir‖^2=1; simp [hunit]
      have hEt t : energy (move x u t)=energy x+t^2 := by rw [energy_move,htu.1,hEu]; ring
      let U i := dot (A i) u/Real.sqrt n
      have hvt t : v (move x u t)=v x-rate n/n*t^2 := by unfold v; rw [hEt]; ring
      have hyt t i : y (move x u t) i = y x i+t*U i := by unfold y U; rw [dot_move]; ring
      have hFt t : F (move x u t) = ∑ i, track P (v x) (rate n/n) (y x i) (U i) t := by
        simp only [F,hvt,hyt,track]
      have hcurv : ∑ i, (-2*(rate n/n)*Heat.eval (dt P) (v x) (y x i)+w i*(U i)^2) ≤ 0 := by
        have he (i) : -2*(rate n/n)*Heat.eval (dt P) (v x) (y x i)+w i*(U i)^2 =
            (w i*⟪restrictTo J (A i),dir.val⟫^2-rate n*w i)/n := by
          unfold U
          rw [dot_extend,div_pow,Real.sq_sqrt hN.le]
          have heq := hP.equation (v x) (y x i)
          change 2*_=w i at heq
          field_simp
          linear_combination -(rate n)*heq
        simp_rw [he,← sum_div,sum_sub_distrib,← mul_sum]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htrace) hN.le
      have hFsym := symmetric_sum P (v x) (rate n/n) (y x) U hε hcurv
      have hfeas : ∀ᶠ t : ℝ in 𝓝 0, move x u t ∈ K := by
        have henergy : ∀ᶠ t : ℝ in 𝓝 0, energy x+t^2 < targetEnergy n :=
          (isOpen_lt (by fun_prop : Continuous (fun t : ℝ ↦ energy x+t^2)) continuous_const).mem_nhds (by simpa using hEx)
        have hwalls : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |y (move x u t) i| ≤ wall := by
          apply Filter.eventually_all.mpr
          intro i
          by_cases hi : i ∈ H
          · filter_upwards with t
            have hh : dot (A i) u=0 := htu.2 i hi
            rw [hyt]; simpa [U,hh] using hx.2 i
          · have hh : |y x i| < wall := lt_of_le_of_ne (hx.2 i) (by simpa [H] using hi)
            have H' : ∀ᶠ t : ℝ in 𝓝 0, |y x i+t*U i| < wall :=
              (isOpen_lt (by fun_prop : Continuous (fun t : ℝ ↦ |y x i+t*U i|)) continuous_const).mem_nhds
                (by simpa using hh)
            filter_upwards [H'] with t ht
            rw [hyt]; exact ht.le
        filter_upwards [locally_feasible hx.1.1 dir.val,henergy,hwalls] with t hc he hw'
        exact ⟨⟨hc,show energy (move x u t) ≤ _ by rw [hEt]; exact he.le⟩,hw'⟩
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
      obtain ⟨t,ht,hk₁,hk₂,hfs⟩ := near_nonzero (hfeas.and ((hneg.eventually hfeas).and hFsym))
      refine ⟨move x u t,hk₁,move x u (-t),hk₂,?_⟩
      rw [hFt,hFt,hEt,hEt,neg_sq]
      change _ < 2*((∑ i, Heat.eval P (v x) (y x i))-ε*energy x)
      nlinarith [mul_pos hε (sq_pos_of_pos ht)])
  refine ⟨x,hx.1.1.1,hx.2,hx.1.2,?_⟩
  rw [hF0] at hvalue
  have hex : energy x=targetEnergy n := hx.2
  simpa [F,v,hex,y] using hvalue

end
end SpencerDiscrepancy.Initial
