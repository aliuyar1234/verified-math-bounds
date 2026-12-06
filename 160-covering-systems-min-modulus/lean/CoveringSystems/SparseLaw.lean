import CoveringSystems.Exponent

namespace CoveringSystems.Exponent

def atom (u ρ : Rat) (e : Nat) : Rat := if e=0 then 1-ρ*u else ρ*(1-u)*u^e

/-- The probability of a particular exponent below the last, folded exponent. -/
theorem law_atom (u ρ : Rat) {n e : Nat} (he : e ≤ n) :
    mass (law u ρ n) (fun v => flag (decide (v=e))) = atom u ρ e := by
  cases e with
  | zero =>
    have id (v : Nat) : flag (decide (v=0)) = 1-flag (decide (1 ≤ v)) := by
      cases v <;> simp [flag] <;> grind
    rw [mass_congr _ id, Fibre.mass_sub, law_total, law_tail u ρ (e := 0) (by omega)]
    simp [atom]
  | succ e =>
    have id (v : Nat) : flag (decide (v=e+1)) = flag (decide (e+1 ≤ v))-flag (decide (e+1+1 ≤ v)) := by
      unfold flag; split <;> split <;> split <;> simp_all <;> first | omega | grind
    rw [mass_congr _ id, Fibre.mass_sub, law_tail u ρ (by omega : e ≤ n), law_tail u ρ he]
    simp only [atom, Nat.succ_ne_zero, ite_false, Rat.pow_succ]; grind only

private theorem weight_const (μ : List (Nat × Rat)) (e : Nat) (f : Nat → Rat) :
    mass μ (fun v => if v=e then f v else 0) = mass μ (fun v => flag (decide (v=e))) * f e := by
  rw [← mass_mul_right]
  apply mass_congr; intro v; by_cases h : v=e <;> simp [h,flag]

private theorem mass_cut (μ : List (Nat × Rat)) (f : Nat → Rat) (m : Nat) :
    mass μ (fun v => if v<m then f v else 0) = ((List.range m).map (fun e =>
      mass μ (fun v => flag (decide (v=e))) * f e)).sum := by
  induction m with
  | zero =>
    have hh := mass_mul_right μ (fun _ => 1) 0
    simpa [Rat.mul_zero] using hh
  | succ m ih =>
    have h (v : Nat) : (if v<m+1 then f v else 0) =
        (if v<m then f v else 0) + (if v=m then f v else 0) := by
      by_cases h : v<m <;> by_cases he : v=m <;> by_cases hh : v<m+1 <;>
        first | omega | (simp [h,he,hh,Rat.add_zero,Rat.zero_add])
    rw [mass_congr _ h, mass_add, ih, weight_const, List.range_succ, List.map_append]
    simp [List.sum_append,Rat.add_zero]

/-- Integrating a finitely supported column requires only its retained point masses. -/
theorem sparse_mass (u ρ : Rat) (n m : Nat) (hm : m ≤ n+1) (f : Nat → Rat) (hf : ∀ v, m ≤ v → f v=0) :
    mass (law u ρ n) f = ((List.range m).map (fun e => atom u ρ e * f e)).sum := by
  have h (v) : f v = if v<m then f v else 0 := by split <;> first | rfl | exact hf v (by omega)
  rw [mass_congr _ h, mass_cut]
  congr 1; apply List.map_congr_left; intro e he
  rw [law_atom u ρ (by have := List.mem_range.mp he; omega)]

end CoveringSystems.Exponent
