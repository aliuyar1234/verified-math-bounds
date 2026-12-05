import Polya.ShellProjection
import Polya.BernsteinIntegration

noncomputable section
namespace Polya.Bernstein
open Finset

def shellRadius (lim : Limits) : ℚ := if lim.dimension = 2 then 2 else 8/5
def leftEnd (lim : Limits) (k : ℕ) := shellRadius lim*k/lim.count
def rightEnd (lim : Limits) (k : ℕ) := shellRadius lim*((k:ℚ)+1)/lim.count

def shellCash (lim : Limits) (k : ℕ) (g : Geometry) (localScale : ℕ) (res : LocalResult) : ℚ :=
  let vols := binVolumes lim.dimension (leftEnd lim k) (rightEnd lim k)
  ((List.range 3).map fun j => (res.bounds[j]!.1:ℚ)*vols[j]!/(g.scale*(localScale:ℚ)*den)).sum

/-- Two bounds on the sum of the link integrals in one regular shell.
These can be supplied separately for the three Bernstein bins. -/
theorem inside_enclosure (gs ls : ℕ) (lim : Limits) (k : ℕ) (hk : k<lim.count)
    (g : Geometry) (res : LocalResult) (s t : ℕ × ℕ)
    (ok : shellOK gs ls lim k g res s t = true)
    (hscale : 0<lim.capacityScale) (m : Fin 3 → ℝ) (gain₁ gain₂ : Fin 3 → ℝ) (G : ℝ)
    (hm : ∀ i, 0≤m i)
    (volumeBound : ∑ i, m i ≤ ((rightEnd lim k^lim.dimension-leftEnd lim k^lim.dimension : ℚ):ℝ))
    (h₁ : G ≤ ∑ i, gain₁ i) (h₂ : G ≤ shellCash lim k g ls res + ∑ i, gain₂ i)
    (u : ∀ i : Fin 3, gain₁ i ≤ ((res.direct[i.val]!:Int):ℝ)/(g.scale*(ls:ℝ)*den)*m i)
    (v : ∀ i : Fin 3, gain₂ i ≤ ((res.bounds[i.val]!.2:Int):ℝ)/(g.scale*(ls:ℝ)*den)*m i) :
    Shell.Enclosure ⟨s.1,t.1,s.2,t.2⟩ ((∑ i, m i)*lim.capacityScale) (G*unit*lim.capacityScale) := by
  let cap := lim.capacityScale
  let cash := shellCash lim k g ls res
  have H := ok
  simp only [shellOK,hk,if_true,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,
    Bool.or_eq_true_iff] at H
  obtain ⟨⟨⟨⟨_,_⟩,nb⟩,nd⟩, ⟨⟨⟨⟨_,vol⟩,de⟩,be⟩,cashOK⟩⟩ := H
  have cp : (0:ℝ)<cap := by exact_mod_cast hscale
  have un : (0:ℝ)<unit := by norm_num [unit]
  have budget (V : Fin 3 → ℝ) (rate : ℕ) (hV : ∀ i, V i ≤ ((rate:ℝ)/unit)*m i) :
      ∑ i, V i ≤ (rate:ℝ)/unit * ∑ i, m i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hV i)
  have ex₁ := budget gain₁ s.1 (fun i => (u i).trans (mul_le_mul_of_nonneg_right (by
    have e := (Array.all_eq_true.mp de) i.val (by omega)
    simp only [decide_eq_true_eq] at e
    simpa [getElem!_pos res.direct i.val (by omega : i.val<res.direct.size)] using
      (Rat.cast_le (K:=ℝ)).mpr e) (hm i)))
  have ex₂ := budget gain₂ t.1 (fun i => (v i).trans (mul_le_mul_of_nonneg_right (by
    have e := (Array.all_eq_true.mp be) i.val (by omega)
    simp only [decide_eq_true_eq] at e
    simpa [getElem!_pos res.bounds i.val (by omega : i.val<res.bounds.size)] using
      (Rat.cast_le (K:=ℝ)).mpr e) (hm i)))
  have vo : (s.2:ℝ)/cap+t.2/cap = ((rightEnd lim k^lim.dimension-leftEnd lim k^lim.dimension:ℚ):ℝ) := by
    change (s.2:ℚ)/cap+t.2/cap=rightEnd lim k^lim.dimension-leftEnd lim k^lim.dimension at vol
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) vol
  refine ⟨mul_nonneg (Finset.sum_nonneg fun i _=>hm i) cp.le,?_,?_,?_⟩
  · have hh := volumeBound.trans_eq vo.symm
    apply (le_div_iff₀ cp).mp
    rwa [add_div]
  · have hh := h₁.trans ex₁
    have ee := mul_le_mul_of_nonneg_right hh (mul_nonneg un.le cp.le)
    convert ee using 1 <;> try dsimp only [cap] <;> field_simp <;> ring
  · refine ⟨(cash:ℝ)*unit*cap,?_,?_⟩
    · have hh := h₂.trans (add_le_add_right ex₂ _)
      have ee := mul_le_mul_of_nonneg_right hh (mul_nonneg un.le cp.le)
      convert ee using 1 <;> try dsimp only [cash,cap] <;> field_simp <;> ring
    · rcases cashOK with h|h
      · left
        have h' : (t.2:ℝ)/cap = 0 := by
          change (t.2:ℚ)/cap=0 at h
          simpa using congrArg (fun q : ℚ => (q:ℝ)) h
        exact_mod_cast (div_eq_zero_iff.mp h').resolve_right cp.ne'
      · right
        have cc : (cash:ℝ) ≤ ((s.1:ℝ)/unit-t.1/unit)*(s.2/cap) := by
          change cash ≤ ((s.1:ℚ)/unit-t.1/unit)*(s.2/cap) at h
          simpa using (Rat.cast_le (K:=ℝ)).mpr h
        have ee := mul_le_mul_of_nonneg_right cc (mul_nonneg un.le cp.le)
        convert ee using 1 <;> field_simp <;> ring

end Polya.Bernstein

