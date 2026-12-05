import Dobrowolski.Spherical.Parameters
import Dobrowolski.Spherical.Trace
import Dobrowolski.Spherical.Uniform
import Dobrowolski.Certificates.RationalLog

namespace Dobrowolski.Spherical

open SpherePacking Real Module NumberField Certificates

namespace Parameters

def entropyUpper (p : Parameters) (k : ℕ) : ℚ :=
  (1+1/(p.inverse:ℚ)+1/((k:ℚ)+1))*logHi ((p.inverse:ℚ)+1)-logLo (p.inverse:ℚ)

def floorLower (p : Parameters) (k : ℕ) : ℚ :=
  1+logLo (314159/100000)-logHi (1-p.cap)-
    (2+2*logHi 41-2*logLo p.gap+logHi (k:ℚ)+1/k)/k-
    2*(1+1/(k:ℚ))*p.entropyUpper k

/-- Uniform field estimate certified using the specified harmonic window. -/
theorem uniform_floor {p : Parameters} {k : ℕ} (h : p.checks k) : UniformTraceFloor k (p.floorLower k) := by
  intro F _ _ hkm r hr
  let m := finrank ℚ F
  have hh := h
  obtain ⟨hk,hv,_,_,hs,hg,hg₁,_⟩ := hh
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hm₀ := hk₀.trans_le hm'
  have hg' : 0 < (p.gap:ℝ) := by exact_mod_cast hg
  have hs' : (p.cap:ℝ) < 1 := by exact_mod_cast hs
  obtain ⟨A,hA,hcode,hlogA⟩ := code_cap h hkm
  let δ : ℝ := p.floorLower k
  let v : ℝ := p.inverse
  let C := 2+2*log 41-2*log (p.gap:ℝ)
  let a := 1+1/v+1/((k:ℝ)+1)
  let E := a*log (v+1)-log v
  have hvr : 0 < v := by dsimp [v]; exact_mod_cast hv
  have ha : 1 ≤ a := by dsimp [a]; linarith only [one_div_pos.mpr hvr,one_div_pos.mpr (by positivity : 0 < (k:ℝ)+1)]
  have hvlog := log_le_log hvr (show v ≤ v+1 by linarith)
  have he : 0 ≤ E := by
    have H := mul_le_mul_of_nonneg_right ha (log_nonneg (show 1 ≤ v+1 by linarith))
    dsimp [E]; linarith only [H,hvlog]
  have hcg := log_nonpos hg'.le (by exact_mod_cast hg₁)
  have hc : 0 ≤ C := by dsimp [C]; linarith [log_nonneg (show (1:ℝ)≤41 by norm_num)]
  have herr := trace_error_mono hk' hm' hc zero_le_one
  simp only [one_mul] at herr
  have h1 := (rational_log_bounds (q := (p.inverse:ℚ)+1) (by positivity)).2
  have h2 := (rational_log_bounds (q := (p.inverse:ℚ)) (by exact_mod_cast hv)).1
  push_cast at h1 h2
  have hE : E ≤ (p.entropyUpper k:ℝ) := by
    change log (v+1) ≤ _ at h1
    change _ ≤ log v at h2
    have HE := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans ha)
    dsimp [E,a,v] at HE ⊢
    push_cast [entropyUpper]
    linarith only [HE,h2]
  have hcap := (rational_log_bounds (q := 1-p.cap) (by linarith)).2
  have hgap := (rational_log_bounds hg).1
  have h41 := (rational_log_bounds (q := 41) (by norm_num)).2
  have hK := (rational_log_bounds (q := (k:ℚ)) (by exact_mod_cast (show 0<k by omega))).2
  push_cast at hcap h41 hK
  have hc' : C+log k+1/k ≤
      2+2*(logHi 41:ℝ)-2*(logLo p.gap:ℝ)+(logHi (k:ℚ):ℝ)+1/k := by
    dsimp [C]; linarith only [hgap,h41,hK]
  have hδ : δ ≤ 1+log π-log (1-(p.cap:ℝ))-
      (C+(log k+1/k))/k-2*(1+1/(k:ℝ))*E := by
    rw [add_assoc C] at hc'
    have H := div_le_div_of_nonneg_right hc' hk₀.le
    have H' := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2*(1+1/(k:ℝ)))
    dsimp [δ,floorLower]; push_cast
    linarith only [H,H',hcap,logPiLo]
  have hmratio : 1 ≤ (m:ℝ)*(1/(k:ℝ)) := by rw [mul_one_div]; exact (one_le_div hk₀).mpr hm'
  have hscale : ((m:ℝ)+1)*E ≤ m*((1+1/(k:ℝ))*E) := by
    linarith only [mul_le_mul_of_nonneg_right hmratio he]
  change log A ≤ -log (p.gap:ℝ)+((m:ℝ)+1)*E at hlogA
  have hF := TraceLattice.spherical_discriminant_floor F r hr (p.cap:ℝ) hs' A hA hcode
  let q := max (m:ℝ) ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
  change (m:ℝ)*(1+log π+log (q/m)-log (1-(p.cap:ℝ)))-
    (2+log (m+1:ℝ)+2*log 41+2*log A) ≤ _ at hF
  change (m:ℝ)*(δ+log (q/m)) ≤ _
  have hx : (C+log ((m:ℝ)+1))/m ≤ 1+log π-log (1-(p.cap:ℝ))-2*(1+1/(k:ℝ))*E-δ := by
    linarith only [hδ,herr]
  have H := (div_le_iff₀ hm₀).mp hx
  dsimp only [C] at H
  linarith only [H,hF,hscale,hlogA]

end Parameters

/-- Rational version of the ordinary colored Blichfeldt floor. -/
def blichfeldtLower (k : ℕ) : ℚ :=
  1+logLo (314159/100000)-(2+2*logHi 41+3*(logHi (k:ℚ)+1/k))/k

theorem uniform_blichfeldt_floor {k : ℕ} (hk : 3 ≤ k) : UniformTraceFloor k (blichfeldtLower k) := by
  apply uniform_blichfeldt hk
  have h41 := (rational_log_bounds (q := 41) (by norm_num)).2
  have hK := (rational_log_bounds (q := (k:ℚ)) (by exact_mod_cast (show 0<k by omega))).2
  push_cast at h41 hK
  have H := div_le_div_of_nonneg_right (show 2+2*log 41+3*(log k+1/k) ≤
    2+2*(logHi 41:ℝ)+3*((logHi (k:ℚ):ℝ)+1/k) by linarith only [h41,hK]) (Nat.cast_nonneg (α := ℝ) k)
  push_cast [blichfeldtLower]
  linarith only [H,logPiLo]

end Dobrowolski.Spherical
