import Rota.Repair.Shape
import Rota.Repair.Five

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two

variable {M : Board} {p : Layout 5} {d : Nat} {y b c : Color} {T : Set Point}
    {g : Fin 3 → Color} {e : Equiv.Perm Color}

def Front (p : Layout 5) (d : Nat) (y : Color) (T : Set Point) (e : Equiv.Perm Color) :=
  ∀ i, atRow p y (e i) ∈ T ↔ i.val < d

theorem initial_size (n : Nat) (hn : n ≤ 5) : {i : Color | i.val < n}.ncard = n := by
  have eq : {i : Color | i.val < n} = range (Fin.castLEEmb hn) := by
    ext i
    exact ⟨fun hi => ⟨⟨i.val,hi⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.isLt⟩
  rw [eq,ncard_range_of_injective (Fin.castLEEmb hn).injective,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem arrange (s : Shape M p d y T) (prio : Color → Nat) (rank : ∀ i, atRow p y i ∈ T ↔
    2 ≤ prio i) : ∃ e, Front p d y T e ∧ Antitone (prio ∘ e) := by
  let e := (Fin.revPerm (n := 5)).trans (Tuple.sort prio)
  have ant : Antitone (prio ∘ e) := fun _ _ le => Tuple.monotone_sort prio (Fin.rev_le_rev.mpr le)
  let A := {i | atRow p y (e i) ∈ T}
  have eq : A.ncard = d := by
    have sub : T ⊆ range (atRow p y ∘ e) := by rw [e.surjective.range_comp]; exact s.sub
    exact (ncard_preimage_of_injective_subset_range ((row_inj p y).comp e.injective) sub).trans s.size
  have down {i j : Color} (le : i ≤ j) (hj : j ∈ A) : i ∈ A :=
    (rank _).mpr (((rank _).mp hj).trans (ant le))
  refine ⟨e,fun i => ⟨fun m => ?_,fun lt => ?_⟩,ant⟩
  · have sub : {j : Color | j.val < i.val+1} ⊆ A :=
      fun j hj => down (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hj)) m
    have n := ncard_le_ncard sub
    rw [initial_size _ (by omega),eq] at n
    exact n
  by_contra hn
  have sub : A ⊆ {j : Color | j.val < i.val} := by
    intro j hj
    exact lt_of_not_ge (fun le => hn (down (Fin.le_iff_val_le_val.mpr le) hj))
  have n := ncard_le_ncard sub
  rw [eq,initial_size _ (by omega)] at n
  omega

theorem minimal_front (M : Board) (gi : Injective g) (s : Shape M p d (g 0) T) :
    ∃ e, Front p d (g 0) T e ∧ Optimal d (interpretation M (window p g e)) := by
  classical
  obtain ⟨a,ha,_⟩ := arrange s (fun i => if atRow p (g 0) i ∈ T then 2 else 0)
    (fun i => by split <;> simp_all)
  obtain ⟨e,he,opt⟩ := order_window M p gi d a
  refine ⟨e,fun i => ?_,opt⟩
  rw [← he i,← ha (a.symm (e i)),a.apply_symm_apply]

theorem front_set (hd : d = 3 ∨ d = 4) (s : Shape M p d (g 0) T) (h : Front p d (g 0) T e) :
    window p g e '' pts (bit d - 1) = T := by
  have check : ∀ n : Fin 5, n = 3 ∨ n = 4 → ∀ i : Fin 5, ∀ j : Fin 3,
      (bit n.val - 1).testBit (addr (i,j)) = true ↔ j = 0 ∧ i.val < n.val := by decide
  let n : Fin 5 := ⟨d,by omega⟩
  have hn : n = 3 ∨ n = 4 := by rcases hd with rfl|rfl <;> decide
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i,j⟩,m,rfl⟩
    obtain ⟨rfl,lt⟩ := (check n hn i j).mp m
    exact (h i).mpr lt
  intro x hx
  obtain ⟨i,rfl⟩ := s.sub hx
  refine ⟨(e.symm i,0),(check n hn _ _).mpr ⟨rfl,(h _).mp ?_⟩,?_⟩
  · rw [e.apply_symm_apply]; exact hx
  simp [window]

theorem middle_frame (h : Input M) (hs : Sparse M) (gi : Injective g) (hd : d = 3 ∨ d = 4)
    (s : Shape M p d (g 0) T) (fr : Front p d (g 0) T e) :
    Frame d (interpretation M (window p g e)) := by
  let f := window p g e
  have fi := window_inj p gi e
  have del (x) (hx : x < d) : interpretation M f (31 ^^^ bit x) := by
    let i : Color := ⟨x,by omega⟩
    have eq : f '' pts (31 ^^^ bit x) = column p (g 0) \ {f (i,0)} := by
      rw [← window_stack p g e 0]; exact del_mask fi i 0
    rw [interpretation,eq]
    exact s.del _ ((fr i).mpr hx)
  have b : interpretation M f 992 := by
    change M.Indep (window p g e '' pts (31 <<< (5*(1:Fin 3).val)))
    rw [stack_mask,window_stack]; exact s.rest _ (gi.ne (by decide))
  have c : interpretation M f 31744 := by
    change M.Indep (window p g e '' pts (31 <<< (5*(2:Fin 3).val)))
    rw [stack_mask,window_stack]; exact s.rest _ (gi.ne (by decide))
  have bad : ¬ interpretation M f 31 := by
    change ¬ M.Indep (window p g e '' pts (31 <<< (5*(0:Fin 3).val)))
    rw [stack_mask,window_stack]; exact s.bad
  exact ⟨local_laws h hs fi (p := e) (fun _ _ => rfl) b (del 0 (by omega)) (del 1 (by omega)),
    c,del,bad,by rw [interpretation,front_set hd s fr]; exact s.dep⟩

theorem front_basis (gi : Injective g) (hd : d = 3 ∨ d = 4)
    (s : Shape M p d (g 0) T) (fr : Front p d (g 0) T e) :
    let f := window p g e
    interpretation M f (bit d - 2) ∧ f '' pts (bit d - 2) ⊆ stack f 0 ∧
    M.closure (f '' pts (bit d - 2)) = M.closure T := by
  let f := window p g e
  have eq := front_set hd s fr
  have mem : f (0,0) ∈ T := (fr 0).mpr (by omega)
  have dif : f '' pts (bit d-2) = T \ {f (0,0)} := by
    have ar : bit d - 2 = (bit d-1) ^^^ bit (addr (0,0)) := by rcases hd with rfl|rfl <;> decide
    rw [ar,remove (window_inj p gi e) _ _ (by change (bit d-1).testBit (addr (0,0)) = true; rcases hd with rfl|rfl <;> decide),eq]
  have sub := sdiff_subset_sdiff_left (t := {f (0,0)}) s.sub
  have ind := (s.del _ mem).subset sub
  refine ⟨by rw [interpretation,dif]; exact ind,?_,?_⟩
  · rw [dif,window_stack]; exact sdiff_subset.trans s.sub
  rw [dif]
  apply same_span sdiff_subset
  rw [s.rankT (by omega),rk_ind ind,ncard_sdiff_singleton_of_mem mem,s.size]

end Rota.Fifteen.Repair
