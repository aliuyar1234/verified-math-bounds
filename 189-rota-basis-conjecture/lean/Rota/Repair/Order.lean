import Rota.TwoDefects
import Rota.Repair.Rules
import Rota.ParallelPair

/-! A least replacement profile exists, even after the initial ordering
has reserved the first d rows for a distinguished subset. -/
namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two

variable {M : Board} {p : Layout 5} {g : Fin 3 → Color} {e : Equiv.Perm Color}

theorem replacement (gi : Injective g) (e : Equiv.Perm Color) (i j : Color) :
    interpretation M (window p g e) (test i j) =
    M.Indep (insert (e j,p (e j) (g 0)) (column p (g 1) \ {(e i,p (e i) (g 1))})) := by
  let f := window p g e
  have eq : f '' pts (992 ^^^ bit (5+i.val)) = column p (g 1) \ {f (i,1)} := by
    rw [← window_stack p g e 1,Nat.add_comm 5]
    exact del_mask (window_inj p gi e) i 1
  have sj : pts (bit j.val) = {(j,0)} := single (j,0)
  rw [interpretation,test,union_pts,image_union,sj,image_singleton,union_singleton,eq]
  rfl

theorem order_window (M : Board) (p : Layout 5) (gi : Injective g) (d : Nat)
    (start : Equiv.Perm Color) :
    ∃ e : Equiv.Perm Color, (∀ i, (start.symm (e i)).val < d ↔ i.val < d) ∧
      Optimal d (interpretation M (window p g e)) := by
  classical
  let cost (e) := number (tests (interpretation M (window p g e)) id)
  let valid (e : Equiv.Perm Color) := ∀ i, (start.symm (e i)).val < d ↔ i.val < d
  have ex : ∃ n, ∃ e, valid e ∧ cost e = n := ⟨_,start,by simp [valid],rfl⟩
  obtain ⟨e,he,hmin⟩ := Nat.find_spec ex
  refine ⟨e,he,?_⟩
  intro u hu
  have ok : valid (u.trans e) := fun i => (he (u i)).trans (hu i)
  have lower : cost e ≤ cost (u.trans e) := hmin.le.trans
    (Nat.find_min' ex ⟨_,ok,rfl⟩)
  have eq : tests (interpretation M (window p g (u.trans e))) id =
      tests (interpretation M (window p g e)) u := by
    unfold tests
    apply List.map_congr_left
    intro x _
    rw [replacement gi,replacement gi]
    rfl
  unfold cost at lower
  rwa [eq] at lower

theorem stuck {d : Nat} (st : Stage M p 4) (gi : Injective g) (e : Equiv.Perm Color)
    (bad : g 0 ∉ good M p)
    (hn : ¬ ∃ p', Stage M p' 4 ∧ Quality M p' d) :
    Stuck (interpretation M (window p g e)) := by
  intro s t u hp hs ht hu
  obtain ⟨p',cols,unchanged⟩ := redistribute p gi e hp
  have all (j) : M.Indep (column p' j) := by
    by_cases h : j ∈ range g
    · obtain ⟨i,rfl⟩ := h
      rw [cols]
      fin_cases i
      · exact hs
      · exact ht
      exact hu
    rw [unchanged j h]
    exact four_others st bad (fun eq => h ⟨0,eq.symm⟩)
  apply hn
  refine ⟨p',⟨?_,Fin.castLEEmb (by decide),fun _ => all _⟩,fun j _ sub _ => (all j).subset sub⟩
  intro j
  rw [(all j).eRk_eq_encard,column_size]; decide

end Rota.Fifteen.Repair
