import SpencerDiscrepancy.Initial
import SpencerDiscrepancy.Wall

/-! Initial value of the regularized maximum at the switching energy. -/

namespace SpencerDiscrepancy.Initial

open Face Profile Heat Finset

noncomputable section

theorem initial_potential {p : Profile.Data} (hp : Valid p) (P : List Term) (hP : ValidHeat P)
    (hwall : ∀ {y : ℝ}, |y| ≤ wall →
      wallDual (conjugate p hp) (477/200) (9/10) y ≤ Heat.eval P 0 y)
    {n : ℕ} (hn : 24 ≤ n) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ x ∈ cube n, (n:ℝ)-energy x=1+q*n ∧
      Dual.potential (regularizer p) (scores A x) (q*n) ≤
        Real.sqrt n*(477/200 + Heat.eval P (var n) 0) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let r := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.mpr hnR
  have hr2 : r^2=(n:ℝ) := Real.sq_sqrt hnR.le
  let c : ℝ := 477/200
  let R : ℝ := 9/10
  have hR : 0 < R := by norm_num [R]
  have hq : 0 < q := by norm_num [q]
  have hroot : Real.sqrt (q*n)=R*r := by
    rw [Real.sqrt_mul hq.le]; norm_num [q,R,r,Real.sqrt_div]
  obtain ⟨x,hx,hE,hw,hQ⟩ := initial_point P hP hn A hA
  have hy (i) : |dot (A i) x| ≤ wall*r := by
    have hh := hw i
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr] at hh
    exact hh
  have hlt : ∀ i, scores A x i < c*r := by
    rintro ⟨i,b⟩
    have hh := abs_le.mp (hy i)
    have hcw := mul_lt_mul_of_pos_right (show wall < c by norm_num [wall,c]) hr
    cases b
    · rw [(scores_pair _ _ _).2]; linarith
    · rw [(scores_pair _ _ _).1]; linarith
  refine ⟨x,hx,by rw [hE]; unfold targetEnergy; ring,?_⟩
  apply (Dual.weak_duality _ _ _ (mul_pos hq hnR) hlt (fun _ _ ↦ conjugate_bound hp)).trans
  unfold Dual.dualValue
  rw [hroot,signed_sum]
  have he (i : Fin n) :
      conjugate p hp ((c*r-scores A x (i,true))/(R*r))/(R*r) +
        conjugate p hp ((c*r-scores A x (i,false))/(R*r))/(R*r) =
        wallDual (conjugate p hp) c R (dot (A i) x/r)/r := by
    rw [(scores_pair _ _ _).1,(scores_pair _ _ _).2]
    have h₁ : (c*r-dot (A i) x)/(R*r)=(c-dot (A i) x/r)/R := by field_simp
    have h₂ : (c*r- -dot (A i) x)/(R*r)=(c+dot (A i) x/r)/R := by field_simp; ring
    rw [h₁,h₂]; unfold wallDual; ring
  simp_rw [he]
  rw [← sum_div]
  have hprice := (sum_le_sum (s := Finset.univ) fun i _ ↦ hwall (hw i)).trans hQ
  calc _ ≤ c*r + (n*Heat.eval P (var n) 0)/r := add_le_add le_rfl (div_le_div_of_nonneg_right hprice hr.le)
       _ = _ := by
         change c*r + (n*Heat.eval P (var n) 0)/r = r*(c+Heat.eval P (var n) 0)
         rw [← hr2]
         field_simp

end
end SpencerDiscrepancy.Initial
