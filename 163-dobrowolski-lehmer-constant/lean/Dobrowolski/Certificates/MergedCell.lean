import Dobrowolski.Certificates.MergeCost
import Dobrowolski.Certificates.LowCell
import Dobrowolski.Spherical.Floor

namespace Dobrowolski.Certificates

open Finset Polynomial Real OrbitDescent TraceOrbit

def PrimeProfile.Stats.mergedCell (s : PrimeProfile.Stats) (a b δ extra : ℚ) (e f : ℕ) : LowCell :=
  let den : ℚ := 2*s.mass*s.height+extra
  ⟨a,b,(s.gainPower*0.6931471803+s.squares*δ)/den,s.squares/den,e,f⟩

/-- A validated cell bounds both quantities for the actual minimal polynomial. -/
theorem merged_cell_sound {w : PrimeProfile} {s : PrimeProfile.Stats} (hc : w.checks s)
    {k j e f : ℕ} {a b δ extra δ₀ : ℚ} (hk : 3 ≤ k)
    (floorBound : UniformTraceFloor k (δ₀:ℝ))
    (hδ : δ ≤ δ₀+logLo (1725/1000))
    (hg : gramGain w.base j) (hp : penaltyValid w.base j s extra)
    (hdeg : logHi ((2*k-1:ℕ):ℚ) < a)
    (hv : (s.mergedCell a b δ extra e f).valid)
    {z : K} (hi : IsIntegral ℤ z) (hz : z≠0) (hn : ∀ n : ℕ, 0<n → z^n≠1)
    (hr : IsConjRoot ℚ z⁻¹ z) (hs : PowerSeparated (minpoly ℤ z))
    (hx : log (minpoly ℤ z).natDegree ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    let d := (minpoly ℤ z).natDegree
    (66012:ℝ)/100000*majorant d < log (mahlerMeasure (minpoly ℤ z)) ∧
      1+(66190:ℝ)/100000*majorant d < mahlerMeasure (minpoly ℤ z) := by
  let d := (minpoly ℤ z).natDegree
  let L := log (mahlerMeasure (minpoly ℤ z))
  have fact := PrimeProfile.checked_stats hc
  have hw : w.weight 1=w.base := by simp [PrimeProfile.weight]
  have dh := degree_threshold (k := 2*k-1) (by omega) (minpoly.natDegree_pos hi) hdeg hx.1
  change 2*k-1 < d at dh
  have hd : 2*k ≤ d := by omega
  have h4 : 4 ≤ d := by omega
  have hL : 0 < L := log_pos (one_lt_measure_of_nontorsion_root (minpoly.ne_zero hi)
    ⟨algebraMap K ℂ z,by rw [aeval_algebraMap_apply,minpoly.aeval,map_zero],
      (_root_.map_ne_zero _).mpr hz,fun n h he => hn n h ((algebraMap K ℂ).injective (by simpa only [map_pow,map_one] using he))⟩)
  let h := 2065/725*log (1725/1000)
  have hlo := (rational_log_bounds (q := (1725/1000)) (by norm_num)).1
  push_cast at hlo
  have hd₀ := (Rat.cast_le (K := ℝ)).mpr hδ
  push_cast at hd₀
  have hdδ : (δ:ℝ) ≤ δ₀+log (1725/1000) := by linarith only [hlo,hd₀]
  have hdisc (i : ↥w.support) :
      (d:ℝ)*((δ:ℝ)-h*(2*(exterior z).card/(d:ℝ))) ≤ log (powerFactor z i.val i.val) := by
    have hn' : 0 < i.val := by
      by_cases h : i.val=1
      · omega
      · exact (fact.prime i.val i.prop h).pos
    have HH := uniform_powered_signature floorBound hi hr hz hn hs h4 hd hn'
    dsimp only at HH
    apply le_trans _ HH
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_sub_right hdδ _
  have HE := effective_profile hi hz hr hs w.support (mem_insert_self ..) fact.prime (fun i => w.weight i.val)
    (hw.symm ▸ fact.base_pos) hL (δ:ℝ) h hdisc
  dsimp only at HE
  rw [fact.mass_eq,fact.height_eq,fact.squares_eq,hw] at HE
  let r := w.base
  let C := exp ((log (gramJ (r+r))-2*log (gramJ r))/(2*(r:ℝ)^2))
  let cost := 4*s.mass*(r:ℝ)^2/C*exp (h*s.squares/(r:ℝ)^2-1)
  have hc' : cost ≤ extra := penalty_le fact.base_pos fact.mass_pos hg hp
  have cm : 0 ≤ cost := by dsimp [cost,C]; positivity
  have hext : 0 < (extra:ℝ) := by exact_mod_cast hp.1
  have pos : 0 < 2*(s.mass:ℝ)*s.height := mul_pos (mul_pos (by norm_num) fact.mass_pos) fact.height_pos
  have H := (div_le_iff₀ (add_pos_of_pos_of_nonneg pos cm)).mp HE
  have hh : ((s.gainPower:ℝ)*0.6931471803+s.squares*δ-s.squares*log (d:ℝ))/
      (2*s.mass*s.height+extra) ≤ L := by
    apply (div_le_iff₀ (add_pos pos hext)).mpr
    change _ ≤ L*(2*s.mass*s.height+cost) at H
    change _ ≤ L*(2*s.mass*s.height+extra)
    linarith only [H,fact.gain_le,mul_le_mul_of_nonneg_left hc' hL.le]
  have hline : ((s.mergedCell a b δ extra e f).intercept:ℝ)-
      (s.mergedCell a b δ extra e f).slope*log (d:ℝ) ≤ L := by
    push_cast [PrimeProfile.Stats.mergedCell]
    convert hh using 1
    ring
  have hb := (s.mergedCell a b δ extra e f).sound hv (by omega : 2 ≤ d) hx hline
  change _ ∧ _ < exp (log (mahlerMeasure (minpoly ℤ z))) at hb
  rwa [exp_log (zero_lt_one.trans_le (one_le_measure (minpoly.ne_zero hi)))] at hb

end Dobrowolski.Certificates
