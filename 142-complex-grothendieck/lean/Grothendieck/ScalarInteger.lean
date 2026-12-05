import Grothendieck.PureSeries
import Mathlib.Data.Nat.Choose.Central

namespace Grothendieck.Pure

theorem centralRatio_eq (j : ℕ) : centralRatio j=(j.centralBinom:ℚ)/4^j := by
  induction j with
  | zero => norm_num [centralRatio,Nat.centralBinom]
  | succ j ih =>
    rw [centralRatio,ih,pow_succ]
    have h : ((j:ℚ)+1)*((j+1).centralBinom:ℚ)=2*(2*j+1)*(j.centralBinom:ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have hc : (2*(j:ℚ)+2)≠0 := by positivity
    field_simp [hc]
    linear_combination (norm := ring_nf) -2*h

def integerScalar (d : ℕ) : ℕ :=
  if d%2=1 then let j := d/2; j.centralBinom*(j.centralBinom/(j+1)) else 0

theorem integerScalar_eq (d : ℕ) :
    (integerScalar d:ℚ)=scalarCoefficient d*4^d := by
  unfold integerScalar scalarCoefficient
  by_cases ho : d%2=1
  · rw [ite_eq_left ho,ite_eq_left ho]
    dsimp only
    let j := d/2
    have he : d=2*j+1 := by dsimp [j]; omega
    change (↑(j.centralBinom*(j.centralBinom/(j+1))):ℚ)=centralRatio j^2/(4*((j:ℚ)+1))*4^d
    rw [he,centralRatio_eq,Nat.cast_mul,Nat.cast_div j.succ_dvd_centralBinom (by positivity),Nat.cast_add,Nat.cast_one,
      pow_succ (4:ℚ) (2*j),Nat.mul_comm 2 j,pow_mul]
    have hh : (j:ℚ)+1≠0 := by positivity
    field_simp [hh]
  · simp [ho]

end Grothendieck.Pure
