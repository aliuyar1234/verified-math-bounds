import Rota.Redistribute
import Rota.DefectNormalize
import Rota.TwoRules

/-! Discharge the two-defect step. The three-column refutation is applied
only after choosing the donor, ordering the two defects and sorting the rows. -/
namespace Rota.Reduction
open Set Initial Function Fifteen Fifteen.Two

theorem window_stack (p : Layout 5) (g : Fin 3 → Color) (e : Equiv.Perm Color) (i) :
    stack (window p g e) i = column p (g i) :=
  e.surjective.range_comp (fun j => (j,p j (g i)))

theorem two_selected {M : Board} (h : Input M) (hs : Sparse M)
    {k : ℕ} {p : Layout 5} (st : Stage M p k)
    {y z b : Color} (hy : y ∉ good M p) (hz : z ∉ good M p) (yz : y ≠ z)
    (hb : b ∈ good M p) (c : Choice M (column p y) (column p b) (column p z))
    (le : (dels M (column p z)).ncard ≤ (dels M (column p y)).ncard) :
    ∃ p', Stage M p' (k+1) := by
  let g : Fin 3 → Color := Split.three y b z
  have gi : Injective g := by
    have yb : y ≠ b := fun e => hy (e.symm ▸ hb)
    have zb : z ≠ b := fun e => hz (e.symm ▸ hb)
    intro i j eq
    fin_cases i <;> fin_cases j <;> norm_num [g,Split.three] at eq ⊢ <;> grind
  let m := profile M (window p g (Equiv.refl _))
  let e := (Fin.revPerm (n := 5)).trans (Tuple.sort m)
  let f := window p g e
  have sort : Antitone (profile M f) := by
    have eq : profile M f = m ∘ e := by
      funext i
      unfold m f
      simp only [profile,comp_apply,window_stack]
      rfl
    rw [eq]
    exact fun _ _ hle => Tuple.monotone_sort m (Fin.rev_le_rev.mpr hle)
  have fi := window_inj p gi e
  have a : stack f 0 = column p y := window_stack p g e 0
  have d : stack f 2 = column p z := window_stack p g e 2
  have u : stack f 1 = column p b := window_stack p g e 1
  have cond : Conditions (interpretation M f) := normalized h fi
    (by rw [a]; exact rank_bad st hy) (by rw [d]; exact rank_bad st hz)
    (by rw [a,d]; exact le) (by rw [a,u,d]; exact c) sort
  have ib : interpretation M f 992 := by
    change M.Indep (f '' pts (31 <<< (5*(1:Fin 3).val)))
    rw [stack_mask,u]; exact hb
  have laws := local_laws h hs fi (p := e) (fun _ _ => rfl) ib cond.y0 cond.y1
  exact improve_window st gi e hy hz (fun bad => Two.impossible _ laws bad (special cond))

theorem two_defects : TwoDefects := by
  intro M h hs k lo hi p st
  by_cases done : k+1 ≤ (good M p).ncard
  · exact ⟨p,stage_of_count (fun j => by
      rw [← Nat.cast_le (α := ℕ∞),cast_rk]; exact st.1 j) done⟩
  obtain ⟨y,z,b,hy,hz,yz,hb,c⟩ := choose_donor st hs h (lo.trans (stage_count st)) (by omega)
  rcases le_total (dels M (column p z)).ncard (dels M (column p y)).ncard with l|l
  · exact two_selected h hs st hy hz yz hb c l
  exact two_selected h hs st hz hy yz.symm hb c.symm l

end Rota.Reduction
