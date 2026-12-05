import Dobrowolski.Spherical.Coefficients
import Dobrowolski.Spherical.Window
import Dobrowolski.Spherical.Entropy

namespace Dobrowolski.Spherical

open SpherePacking Real Finset

structure Parameters where
  inverse : ℕ
  width : ℕ
  edge : ℚ
  cap : ℚ
  gap : ℚ
  deriving DecidableEq

namespace Parameters

def weight (w j : ℕ) := (j+1)*(w+1-j)
def cross (w : ℕ) := ∑ j ∈ range w, weight w j * weight w (j+1)
def energy (w : ℕ) := ∑ j ∈ range (w+1), weight w j^2

def checks (p : Parameters) (k : ℕ) : Prop :=
  let t := 1/(p.inverse:ℚ)
  let d := (k:ℚ)+1
  let j := t-p.width/d
  3 ≤ k ∧ 0 < p.inverse ∧ 0 ≤ p.edge ∧ 0 ≤ p.cap ∧ p.cap < 1 ∧ 0 < p.gap ∧ p.gap ≤ 1 ∧
  0 ≤ j ∧ 0 ≤ 1+j-2/d ∧ p.edge^2*(1+2*t+2/d)^2 ≤ j*(1+j-2/d) ∧
  (p.cap+p.gap)*energy p.width ≤ 2*p.edge*cross p.width

instance (p : Parameters) (k : ℕ) : Decidable (p.checks k) := by unfold checks; infer_instance

/-- All larger dimensions use the same finite vector and spectral gap.
The cutoff increases with the ambient dimension. -/
theorem code_cap {p : Parameters} {k m : ℕ} (h : p.checks k) (hm : k ≤ m) :
    let D : ℝ := (m:ℝ)+1
    let d₀ : ℝ := (k:ℝ)+1
    let v : ℝ := p.inverse
    ∃ A : ℕ, 0 < A ∧ (∀ C : SphericalCode (m+1) (p.cap:ℝ), C.points.card ≤ A) ∧
      log A ≤ -log (p.gap:ℝ)+D*((1+1/v+1/d₀)*log (v+1)-log v) := by
  obtain ⟨hk,hv,ha,hs,hs₁,hg,hg₁,hj,hℓ,hnum,hvec⟩ := h
  let D := m+1
  let d₀ := k+1
  let t := 1/(p.inverse:ℝ)
  let w := p.width
  have hn : 3 ≤ d₀ := by dsimp [d₀]; omega
  have hD : d₀ ≤ D := by dsimp [D,d₀]; omega
  have hdpos : 0 < (d₀:ℝ) := by exact_mod_cast (show 0<d₀ by omega)
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hDD : (d₀:ℝ) ≤ D := by exact_mod_cast hD
  have hvr : 0 < (p.inverse:ℝ) := by exact_mod_cast hv
  have ht : 0 < t := by dsimp [t]; positivity
  have hj' : 0 ≤ t-w/(d₀:ℝ) := by
    have H := (Rat.cast_le (K := ℝ)).mpr hj
    dsimp [t,w,d₀]; push_cast at H ⊢; exact H
  have hℓ' : 0 ≤ 1+(t-w/(d₀:ℝ))-2/d₀ := by
    have H := (Rat.cast_le (K := ℝ)).mpr hℓ
    dsimp [t,w,d₀]; push_cast at H ⊢; exact H
  have hnum' : (p.edge:ℝ)^2*(1+2*t+2/d₀)^2 ≤ (t-w/(d₀:ℝ))*(1+(t-w/(d₀:ℝ))-2/d₀) := by
    have H := (Rat.cast_le (K := ℝ)).mpr hnum
    dsimp [t,w,d₀]; push_cast at H ⊢; exact H
  let L := ⌈(D:ℝ)*t⌉₊
  let b := L-w
  have hL₁ : (D:ℝ)*t ≤ L := Nat.le_ceil _
  have hL₂ : (L:ℝ) < D*t+1 := Nat.ceil_lt_add_one (by positivity)
  have hwD : (w:ℝ) ≤ D*t := by
    have H := (div_le_iff₀ hdpos).mp (by linarith only [hj'] : (w:ℝ)/d₀ ≤ t)
    linarith only [H,mul_le_mul_of_nonneg_right hDD ht.le]
  have hw : w ≤ L := by exact_mod_cast hwD.trans hL₁
  have hb : b+w=L := Nat.sub_add_cancel hw
  have hLt : 0 < L := by exact_mod_cast ((mul_pos hDpos ht).trans_le hL₁)
  have he (j : ℕ) (hj : j<w) : (p.edge:ℝ) ≤ Gegenbauer.jacobiCoefficient D 0 (b+j) := by
    apply edge_lower hn hD ht _ _ hj' hℓ' hnum'
    · apply hL₁.trans
      exact_mod_cast (show L ≤ b+j+w by omega)
    · have h := (show b+j≤L by omega)
      have hh : ((b+j:ℕ):ℝ) ≤ L := by exact_mod_cast h
      exact hh.trans hL₂.le
  let v (i : ℕ) : ℝ := weight w i
  have hzero : 0 < v 0 := by dsimp [v,weight]; positivity
  have hRay := weighted_window D b w v (fun _ => Nat.cast_nonneg _) hzero he
  rw [hb] at hRay
  have ec : (energy w:ℝ)=∑ j ∈ range (w+1), v j^2 := by simp [energy,v]
  have cr : (cross w:ℝ)=∑ j ∈ range w, v j*v (j+1) := by simp [cross,v]
  rw [← ec,← cr] at hRay
  have hE : 0 < (energy w:ℝ) := by
    rw [ec]
    exact (sq_pos_of_pos hzero).trans_le (single_le_sum (fun j _ => sq_nonneg (v j)) (by simp))
  have hg' : 0 < (p.gap:ℝ) := by exact_mod_cast hg
  have hc' : (p.cap:ℝ)+p.gap ≤ Jacobi.topEigenvalue D 0 L := by
    apply le_trans _ hRay
    apply (le_div_iff₀ hE).mpr
    exact_mod_cast hvec
  let B : ℝ := ((D+L).choose L:ℝ)/(p.gap:ℝ)
  have hch : 0 < (D+L).choose L := Nat.choose_pos (by omega)
  have hch' : (1:ℝ) ≤ (D+L).choose L := by exact_mod_cast hch
  have hB : 1 ≤ B := (le_div_iff₀ hg').mpr (by rw [one_mul]; exact (by exact_mod_cast hg₁ : (p.gap:ℝ)≤1).trans hch')
  let A := ⌊B⌋₊
  have hA := Nat.floor_pos.mpr hB
  refine ⟨A,hA,?_,?_⟩
  · intro C
    apply Nat.le_floor
    exact cardinal_spectral (hn.trans hD) hLt (by exact_mod_cast hs) (by exact_mod_cast hs₁) hg' hc' C
  · have hh := log_le_log (by exact_mod_cast hA : 0 < (A:ℝ)) (Nat.floor_le (zero_le_one.trans hB))
    have hc := binomial_log_bound D L p.inverse hv
    dsimp only [B] at hh
    rw [log_div (by positivity) hg'.ne'] at hh
    have hl := log_nonneg (show (1:ℝ) ≤ (p.inverse:ℝ)+1 by linarith)
    have hcut : (L:ℝ) ≤ (D:ℝ)*(t+1/d₀) := by
      have h := (one_le_div hdpos).mpr hDD
      have he : (D:ℝ)*(1/(d₀:ℝ))=D/d₀ := by ring
      rw [mul_add,he]; linarith only [h,hL₂]
    rw [← Nat.cast_add_one m,← Nat.cast_add_one k]
    change log (A:ℝ) ≤ -log (p.gap:ℝ)+(D:ℝ)*((1+t+1/(d₀:ℝ))*log ((p.inverse:ℝ)+1)-log p.inverse)
    linarith only [hc,hh,mul_le_mul_of_nonneg_right hcut hl]

end Parameters
end Dobrowolski.Spherical
