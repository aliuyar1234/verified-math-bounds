import AmbidextrousSofa.PhysicalHinge
import AmbidextrousSofa.ReferenceWitness

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory Slices

theorem tent_hinge {t n : ℝ} (hk : 0<t+n) (b c x : ℝ) :
    tent t n b c x=t*x-b-(t+n)*max 0 (x-apex t n b c) := by
  let a := apex t n b c
  have he : (t+n)*a=n-c+b := by dsimp [a,apex];field_simp
  have hd : (t*x-b)-(n*(1-x)-c)=(t+n)*(x-a) := by linarith only [he]
  by_cases h : x≤a
  · have hh : t*x-b ≤ n*(1-x)-c := sub_nonpos.mp (hd.trans_le (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h)))
    rw [tent,min_eq_left hh,max_eq_left (sub_nonpos.mpr h)]
    ring
  · have hh : n*(1-x)-c ≤ t*x-b := sub_nonneg.mp (hd.ge.trans' (mul_nonneg hk.le (sub_nonneg.mpr (le_of_not_ge h))))
    rw [tent,min_eq_right hh,max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    linarith only [hd]

theorem mean_tent {t n l r : ℝ} (hk : 0<t+n) (hlr : l<r) (b c : ℝ) :
    mean l r (tent t n b c)=t*((l+r)/2)-b-(t+n)*hingeMean l r (apex t n b c) := by
  let a := apex t n b c
  let g := fun x : ℝ => max 0 (x-a)
  have he : tent t n b c=(fun x => (t*x+(-b))+(-(t+n))*g x) := by
    funext x
    rw [tent_hinge hk]
    dsimp [g,a]
    ring
  rw [he,mean_add ((by fun_prop : Continuous (fun x : ℝ => t*x+(-b))).intervalIntegrable _ _)
    ((by dsimp [g];fun_prop : Continuous (fun x : ℝ => (-(t+n))*g x)).intervalIntegrable _ _),
    mean_linear hlr,mean_scale]
  change _+(-(t+n))*hingeMean l r a=_
  ring

theorem tent_bracket_rows {t n l r A B b c : ℝ} (hk : 0<t+n) (hlr : l<r) (hAB : A<B)
    (bounds : apex t n b c ∈ Icc A B) (loss : ℝ) (base : mean l r (tent t n b c) ≤ loss) :
    (r≤A → t*((l+r)/2)-b ≤ loss) ∧ (B≤l → n*(1-(l+r)/2)-c ≤ loss) ∧
    t*((l+r)/2)-b-(t+n)*(hingeMean l r A+
      (hingeMean l r B-hingeMean l r A)/(B-A)*(apex t n b c-A)) ≤ loss := by
  let a := apex t n b c
  have ha : (t+n)*a=n-c+b := by dsimp [a,apex];field_simp
  rw [mean_tent hk hlr] at base
  refine ⟨?_,?_,?_⟩
  · intro h
    have hr := h.trans bounds.1
    have hn : ¬apex t n b c≤l := not_le.mpr (hlr.trans_le hr)
    simpa [hingeMean_exact hlr,hn,hr] using base
  · intro h
    have he := bounds.2.trans h
    rw [hingeMean_exact hlr,ite_eq_left he] at base
    change t*((l+r)/2)-b-(t+n)*((l+r)/2-a) ≤ loss at base
    linarith only [base,ha]
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hingeMean_secant hlr hAB bounds) hk.le) _).trans base

end AmbidextrousSofa.Ordered
