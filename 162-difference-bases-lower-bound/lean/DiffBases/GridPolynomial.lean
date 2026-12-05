import DiffBases.GridCertificate
import DiffBases.GridParameters

namespace DiffBases.KernelGrid

theorem IntervalCheck.sound {t : IntervalCheck} {p : Polynomial}
    (hgrid : t.passes p = true) (hparam : t.parameters p = true) {x : ℝ}
    (hl : (t.left:ℝ) ≤ p.grid*x) (hr : (p.grid:ℝ)*x ≤ t.right) : (t.level:ℝ) ≤ p.value x := by
  simp only [parameters,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hparam
  obtain ⟨⟨⟨hq,hg,hp,hn,hl',hr'⟩,hterms⟩,hm⟩ := hparam
  have H := grid_interval_lower hq hg p.modes t.extent (by exact_mod_cast hn) hl' hr'
    (fun v hv ↦ (hterms v hv).1) (fun v hv ↦ (hterms v hv).2) hgrid hm x hl hr
  have hp' : (0:ℝ) < p.normalization := by exact_mod_cast hp
  apply (le_div_iff₀ hp').mpr
  push_cast at H
  linarith

end DiffBases.KernelGrid
