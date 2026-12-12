import Rota.Repair.Gain
import Rota.Repair.Donors

namespace Rota.Reduction
open Set Initial Function Matroid Fifteen Fifteen.Repair

structure Shape (M : Board) (p : Layout 5) (d : Nat) (y : Color) (T : Set Point) : Prop where
  rest : ∀ i, i ≠ y → M.Indep (column p i)
  sub : T ⊆ column p y
  size : T.ncard = d
  dep : ¬ M.Indep T
  del : ∀ x ∈ T, M.Indep (column p y \ {x})

def Isolated (M : Board) (d : Nat) :=
  ∃ (p : Layout 5) (y b i : Color) (T : Set Point), Shape M p d y T ∧ b ≠ y ∧
    (∀ x ∈ T, x.1 ≠ i) ∧ (∀ x ∈ column p b, x ∉ M.closure T) ∧
    ∀ x ∈ column p b, x.1 ≠ i → x ∈ M.closure (column p y)

variable {M : Board} {p : Layout 5} {d : Nat} {y : Color} {T : Set Point}

theorem shape_of_failure (h : Input M) (st : Stage M p 4) (q : Quality M p d)
    (hn : ¬ ∃ p', Stage M p' 4 ∧ Quality M p' (d+1)) :
    ∃ y T, Shape M p d y T := by
  have fail : ¬ Quality M p (d+1) := fun qual => hn ⟨p,st,qual⟩
  unfold Quality at fail
  push Not at fail
  obtain ⟨j,X,hx,sz,dep⟩ := fail
  have lo : ¬ X.encard < d := fun lt => dep (q j X hx lt)
  rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt] at lo sz
  have size : X.ncard = d := by omega
  have bad : j ∉ good M p := fun hj => dep (Matroid.Indep.subset hj hx)
  have circ : M.IsCircuit X := isCircuit_iff_forall_ssubset.mpr
    ⟨(not_indep_iff (h.ground _)).mp dep,fun D sub => q j D (sub.subset.trans hx) (by
      rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt,← size]; exact ncard_lt_ncard sub)⟩
  refine ⟨j,X,fun i hi => four_others st bad hi,hx,size,dep,?_⟩
  intro x mx
  have sub : column p j ⊆ M.closure (column p j \ {x}) := by
    intro z mz
    by_cases zx : z = x
    · subst z
      exact M.closure_subset_closure (sdiff_subset_sdiff_left hx)
        (circ.mem_closure_sdiff_singleton_of_mem mx)
    exact h.inside _ ⟨mz,zx⟩
  have m := rk_mono M sub
  rw [rank_bad st bad,rk_cl] at m
  apply ind_of_rk
  rw [ncard_sdiff_singleton_of_mem (hx mx),col_card]
  exact m

namespace Shape
variable (s : Shape M p d y T)
include s

theorem bad : y ∉ good M p := fun hy => s.dep (Matroid.Indep.subset hy s.sub)

theorem rkH (hd : 1 ≤ d) : rk M (column p y) = 4 := by
  obtain ⟨x,hx⟩ := (ncard_pos (Set.toFinite T)).mp (by rw [s.size]; omega)
  have ge := ind_le (s.del x hx) sdiff_subset
  rw [ncard_sdiff_singleton_of_mem (s.sub hx),col_card] at ge
  have lt : rk M (column p y) < 5 :=
    lt_of_not_ge (fun le => s.bad (ind_of_rk (by rw [col_card]; exact le)))
  omega

theorem stage (hd : 1 ≤ d) : Stage M p 4 := almost s.rest (s.rkH hd).ge

theorem rankT (hd : 1 ≤ d) : rk M T = d-1 := by
  obtain ⟨x,hx⟩ := (ncard_pos (Set.toFinite T)).mp (by rw [s.size]; omega)
  have ge := ind_le ((s.del x hx).subset (sdiff_subset_sdiff_left s.sub)) sdiff_subset
  rw [ncard_sdiff_singleton_of_mem hx,s.size] at ge
  have lt : rk M T < d := lt_of_not_ge (fun le => s.dep (ind_of_rk (by rw [s.size]; exact le)))
  omega

theorem quality : Quality M p d := by
  intro j X sub lt
  by_cases ne : j = y
  · subst j
    rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt] at lt
    have no : ¬ T ⊆ X := fun inc => (not_lt_of_ge (s.size.ge.trans (ncard_le_ncard inc))) lt
    obtain ⟨x,hx,out⟩ := not_subset.mp no
    exact (s.del x hx).subset (by grind)
  exact (s.rest _ ne).subset sub

end Shape
end Rota.Reduction
