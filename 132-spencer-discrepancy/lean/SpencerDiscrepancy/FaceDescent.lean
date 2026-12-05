import SpencerDiscrepancy.FaceMotion
import SpencerDiscrepancy.Initial
import SpencerDiscrepancy.Clock

/-! Compact descent from one residual energy to the next for both clocks. -/

namespace SpencerDiscrepancy.Face

open Profile Filter Topology Set

noncomputable section

def residual {n : ℕ} (x : Fin n → ℝ) : ℝ := n-energy x

theorem residual_continuous {n : ℕ} : Continuous (@residual n) := continuous_const.sub energy_continuous

theorem descend {p : Profile.Data} (hp : Valid p) (hBV : budget p < V p)
    {n : ℕ} [Nonempty (Fin n)] (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ cube n) (s₀ s₁ C : ℝ) (d : ℝ → ℝ)
    (hstart : residual x₀ ∈ Icc s₀ s₁) (hs : 2 ≤ s₀)
    (hc : Continuous d) (hd : ∀ s ∈ Icc s₀ s₁, 0 < d s ∧ d s ≤ s-1)
    (hstep : ∀ s ∈ Ioc s₀ s₁, ∀ k : ℕ, s ≤ k → ∃ α : ℝ,
      (∀ᶠ t : ℝ in 𝓝 0, d (s-t^2)=d s-α*t^2) ∧
      ∀ S : ℝ, 0 < S → min ((k:ℝ)/(k-1)*S) (k*V p) ≤ α*(S+C)) :
    ∃ x ∈ cube n, residual x=s₀ ∧
      scorePotential p A x (d s₀) C ≤ scorePotential p A x₀ (d (residual x₀)) C := by
  let K := cube n ∩ residual ⁻¹' Icc s₀ s₁
  let L := K ∩ {x | residual x=s₀}
  let F (x : Fin n → ℝ) := scorePotential p A x (d (residual x)) C
  have hK : IsCompact K := (cube_compact n).inter_right (isClosed_Icc.preimage residual_continuous)
  have hL : IsCompact L := hK.inter_right (isClosed_eq residual_continuous continuous_const)
  have hdc : Continuous (fun x : Fin n → ℝ ↦ d (residual x)) := hc.comp residual_continuous
  have hF : ContinuousOn F K := by
    apply ContinuousOn.sub (signed_potential_continuous A _ (regularizer_continuous hp) _
      hdc.continuousOn (fun x hx ↦ (hd _ hx.2).1))
    exact continuousOn_const.div (Real.continuous_sqrt.comp hdc).continuousOn
      (fun x hx ↦ (Real.sqrt_pos.mpr (hd _ hx.2).1).ne')
  obtain ⟨x,hx,hmin⟩ := compact_descent hK hL (fun _ hx ↦ hx.1) ⟨hx₀,hstart⟩ F energy
    hF energy_continuous.continuousOn (M := n)
    (fun x hx ↦ by
      have hh := energy_le hx.1
      have he : 0 ≤ energy x₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith) (by
      intro ε hε x hx hnot
      let s := residual x
      have hsr : s ∈ Icc s₀ s₁ := hx.2
      have hgt : s₀ < s := lt_of_le_of_ne hsr.1 (fun h ↦ hnot ⟨hx,h.symm⟩)
      have hk : s ≤ (free x).card := residual_le_free hx.1
      have hk' : 2 ≤ (free x).card := by exact_mod_cast (show (2:ℝ) ≤ (free x).card by linarith)
      obtain ⟨α,hlin,hcost⟩ := hstep s ⟨hgt,hsr.2⟩ _ hk
      obtain ⟨u,htan,hunit,hcube,hdecr⟩ := motion hp A hA x hx.1 (d s) α C ε
        (hd _ hsr).1 hε hk' (by linarith [(hd _ hsr).2]) hBV hcost
      have hent t : energy (move x u t) = energy x+t^2 := by rw [energy_move,htan,hunit]; ring
      have hres t : residual (move x u t)=s-t^2 := by dsimp [residual,s]; rw [hent]; ring
      have hsm : ∀ᶠ t : ℝ in 𝓝 0, s₀ < s-t^2 :=
        (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ ↦ s-t^2))).mem_nhds (by simpa using hgt)
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
      obtain ⟨t,ht,hu,hv,hl,hr,hdiff⟩ := Initial.near_nonzero
        (hcube.and ((hneg.eventually hcube).and (hlin.and (hsm.and hdecr))))
      have hs' : s-t^2 ∈ Icc s₀ s₁ := ⟨hr.le,by linarith [hsr.2,sq_nonneg t]⟩
      refine ⟨move x u t,⟨hu,show residual (move x u t) ∈ _ by rw [hres]; exact hs'⟩,
        move x u (-t),⟨hv,show residual (move x u (-t)) ∈ _ by rw [hres,neg_sq]; exact hs'⟩,?_⟩
      dsimp only [F]
      rw [hres,hres,neg_sq,hl,hent,hent,neg_sq]
      change _ < 2*(scorePotential p A x (d s) C-ε*energy x)
      nlinarith only [hdiff,mul_pos hε (sq_pos_of_pos ht)])
  exact ⟨x,hx.1.1,hx.2,by simpa only [F,show residual x=s₀ from hx.2] using hmin⟩

theorem ordinary {p : Profile.Data} (hp : Valid p) (hBV : budget p < V p)
    {n : ℕ} [Nonempty (Fin n)] (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ cube n) {s₁ : ℝ} (hs₁ : 2 ≤ s₁) (hs : s₁ ≤ residual x₀) :
    ∃ x ∈ cube n, residual x=s₁ ∧
      scorePotential p A x (s₁-1) (V p) ≤ scorePotential p A x₀ (residual x₀-1) (V p) := by
  apply descend hp hBV A hA x₀ hx₀ s₁ (residual x₀) (V p) (fun s ↦ s-1) ⟨hs,le_rfl⟩ hs₁ (by fun_prop)
  · intro s hs
    exact ⟨by linarith [hs.1],le_rfl⟩
  · intro s hs k hk
    have hk' : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith [hs.1])
    refine ⟨1,Filter.Eventually.of_forall (fun t ↦ by ring),fun S _ ↦ ?_⟩
    have h := cost_le_sum (l := k-1) (k := k) (by omega) (by omega) S (V p)
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using h

theorem terminal_clock {p : Profile.Data} (hp : Valid p) (hBV : budget p < V p)
    {n : ℕ} [Nonempty (Fin n)] (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    (x₁ : Fin n → ℝ) (hx₁ : x₁ ∈ cube n) {s₀ s₁ : ℝ} (hs₀ : 2 ≤ s₀) (hs₁ : s₁ ≤ 20)
    (hs : s₀ ≤ s₁) (hstart : residual x₁=s₁) (hclock : 0 < Clock.clock s₁ s₀) :
    ∃ x ∈ cube n, residual x=s₀ ∧
      Dual.potential (regularizer p) (scores A x) (Clock.clock s₁ s₀) ≤
      Dual.potential (regularizer p) (scores A x₁) (s₁-1) := by
  obtain ⟨x,hx,he,hp'⟩ := descend hp hBV A hA x₁ hx₁ s₀ s₁ 0 (Clock.clock s₁)
    (by simpa [hstart] using hs) hs₀ (Clock.continuous_clock s₁)
    (fun s hs ↦ ⟨hclock.trans_le (Clock.clock_mono s₁ hs.1),Clock.clock_le hs.2⟩) (by
      intro s hs' k hk
      let m := ⌈s⌉₊
      have hsm : s ≤ (m : ℝ) := Nat.le_ceil s
      have hms : (m : ℝ) < s+1 := Nat.ceil_lt_add_one (by linarith [hs'.1])
      have hm : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith [hs'.1])
      have h20 : m ≤ 20 := Nat.ceil_le.mpr (by exact_mod_cast hs'.2.trans hs₁)
      have hmk : m ≤ k := Nat.ceil_le.mpr hk
      have hm' : (0 : ℝ) < m-1 := sub_pos.mpr (by exact_mod_cast (show (1:ℕ) < m by omega))
      have hkm : (m:ℝ) ≤ k := by exact_mod_cast hmk
      have hk' : (0:ℝ) < k-1 := by linarith
      let r := m-2
      have hr : r < 20 := by dsimp [r]; omega
      have hc : (r:ℝ) = (m:ℝ)-2 := by dsimp [r]; rw [Nat.cast_sub hm]; norm_num
      refine ⟨(m:ℝ)/(m-1),?_,fun S hS ↦ ?_⟩
      · have ht : ∀ᶠ t : ℝ in 𝓝 0, (r:ℝ)+1 < s-t^2 :=
          (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ ↦ s-t^2))).mem_nhds
            (by simp; linarith)
        filter_upwards [ht] with t ht'
        have hh := Clock.clock_difference s₁ s (s-t^2) r hr ht'.le
          (by linarith [sq_nonneg t]) (by linarith)
        rw [hc] at hh
        convert hh using 1 <;> ring
      · apply (min_le_left _ _).trans
        rw [add_zero]
        apply mul_le_mul_of_nonneg_right _ hS.le
        rw [div_le_div_iff₀ hk' hm']
        linarith)
  exact ⟨x,hx,he,by simpa [scorePotential,hstart,Clock.clock_start] using hp'⟩

end
end SpencerDiscrepancy.Face
