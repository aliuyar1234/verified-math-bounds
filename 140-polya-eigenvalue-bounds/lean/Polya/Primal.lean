import Polya.Shell

namespace Polya.Shell

/-- Each amount is an integer numerator in the common denominator d. -/
def checkLoads (d : ℕ) : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → Bool
  | [], [], m, g => m==0 && g==0
  | (r,c)::ss, x::xs, m, g =>
    x≤d*c && x≤m && r*x≤g && checkLoads d ss xs (m-x) (g-r*x)
  | _, _, _, _ => false

theorem allocation_of_loads {d : ℕ} (hd : 0<d) (ss : List (ℕ × ℕ)) (xs : List ℕ)
    (m g : ℕ) (h : checkLoads d ss xs m g = true) :
    Allocation ss ((m:ℝ)/d) ((g:ℝ)/d) := by
  induction ss generalizing m g xs with
  | nil =>
    cases xs with
    | nil =>
      simp [checkLoads] at h
      simp [h.1,h.2,Allocation.nil]
    | cons => simp [checkLoads] at h
  | cons rc ss ih =>
    obtain ⟨r,c⟩ := rc
    cases xs with
    | nil => simp [checkLoads] at h
    | cons x xs =>
      simp only [checkLoads,Bool.and_eq_true_iff,decide_eq_true_eq] at h
      obtain ⟨⟨⟨cap,hm⟩,hg⟩,rest⟩:=h
      have hp : (0:ℝ)<d := by exact_mod_cast hd
      have recu := ih xs _ _ rest
      have hh := Allocation.cons (rate:=r) recu ((x:ℝ)/d) (by positivity)
        ((div_le_iff₀ hp).mpr (show (x:ℝ)≤c*(d:ℝ) by exact_mod_cast ((Nat.mul_comm d c) ▸ cap)))
      rw [Nat.cast_sub hm,Nat.cast_sub hg,Nat.cast_mul] at hh
      convert hh using 1 <;> ring

/-- Exact rational loads attaining the dual upper bound certify the
optimum of the finite program as well as a bound for feasible states. -/
theorem feasible_from_loads {ss : List (ℕ × ℕ)} {xs : List ℕ} {d m g t a c s : ℕ}
    (hd : 0<d) (hs : 0<s) (checked : checkLoads d ss xs m g = true)
    (cash : a*(m+t) ≤ c*s*d+g) :
    Feasible ss a c s (((m:ℝ)+t)/(d*s)) ((t:ℝ)/(d*s)) := by
  have sm : (s:ℝ)≠0 := by exact_mod_cast hs.ne'
  have dm : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  refine ⟨hs,by positivity,m/d,g/d,allocation_of_loads hd ss xs m g checked,?_,?_⟩
  · field_simp <;> ring
  · have hh : (a:ℝ)*(m+t) ≤ c*s*d+g := by exact_mod_cast cash
    field_simp
    nlinarith only [hh]

end Polya.Shell

