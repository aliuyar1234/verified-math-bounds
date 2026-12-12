import ES7.Cases

/-! Pair ranks. A threshold of n in these definitions counts turns, so it
corresponds to n+1 edges in the paper. Pair endpoints are supplied separately. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} (F : Frame S)

def inc (V : Finset ℝ) (c : Bool) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | n+1, x, y => ∃ a ∈ V, a < x ∧ F.turn c a x y ∧ inc V c n a x

def out (V : Finset ℝ) (c : Bool) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | n+1, x, y => ∃ b ∈ V, y < b ∧ F.turn c x y b ∧ out V c n y b

variable {F} {V W : Finset ℝ} {c : Bool} {a b d x y z : ℝ} {m n : ℕ}

theorem inc.zero : F.inc V c 0 x y := by trivial
theorem out.zero : F.out V c 0 x y := by trivial

theorem inc.next (h : F.inc V c n x y) (hx : x ∈ V) (xy : x < y)
    (turn : F.turn c x y z) : F.inc V c (n+1) y z := ⟨x,hx,xy,turn,h⟩

theorem out.next (h : F.out V c n y z) (hz : z ∈ V) (yz : y < z)
    (turn : F.turn c x y z) : F.out V c (n+1) x y := ⟨z,hz,yz,turn,h⟩

theorem inc.shrink (h : F.inc V c (n+1) x y) : F.inc V c n x y := by
  induction n generalizing x y with
  | zero => exact inc.zero
  | succ n ih =>
    obtain ⟨a,ha,ax,t,u⟩ := h
    exact (ih u).next ha ax t

theorem out.shrink (h : F.out V c (n+1) x y) : F.out V c n x y := by
  induction n generalizing x y with
  | zero => exact out.zero
  | succ n ih =>
    obtain ⟨a,ha,ax,t,u⟩ := h
    exact (ih u).next ha ax t

theorem inc.restrict (h : F.inc V c n x y) (sub : ∀ i ∈ V, i < x → i ∈ W) :
    F.inc W c n x y := by
  induction n generalizing x y with
  | zero => exact inc.zero
  | succ n ih =>
    obtain ⟨a,ha,ax,t,u⟩ := h
    exact (ih u (fun i hi ia => sub i hi (ia.trans ax))).next (sub _ ha ax) ax t

theorem inc.widen (h : F.inc V c n x y) (sub : V ⊆ W) : F.inc W c n x y :=
  h.restrict (fun _ hi _ => sub hi)

theorem inc.witness (h : F.inc V c n x y) (sub : V ⊆ F.Q)
    (hx : x ∈ V) (hy : y ∈ V) (xy : x < y) : F.Ends c V (n+2) y ∧
    ∃ T ⊆ V, T.card = n+2 ∧ F.chain c T ∧ x ∈ T ∧ y ∈ T ∧ ∀ i ∈ T, i ≠ y → i ≤ x := by
  suffices hh : ∃ T ⊆ V, T.card = n+2 ∧ F.chain c T ∧ x ∈ T ∧ y ∈ T ∧ ∀ i ∈ T, i ≠ y → i ≤ x by
    refine ⟨?_,hh⟩
    obtain ⟨T,ts,tl,tc,_,yt,last⟩ := hh
    exact ⟨T,ts,tl,tc,yt,fun i hi => (eq_or_ne i y).elim (·.le)
      (fun ne => (last i hi ne).trans xy.le)⟩
  induction n generalizing x y with
  | zero =>
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_pair xy.ne,?_,
      by simp,by simp,?_⟩
    · intro i hi j hj k hk ij jk
      simp only [mem_insert,mem_singleton] at hi hj hk
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rcases hk with h' | h' <;> linarith
    simp_all
  | succ n ih =>
    obtain ⟨a,ha,ax,t,u⟩ := h
    obtain ⟨T,ts,tl,tc,at',xt,last⟩ := ih u ha hx ax
    have mx : ∀ i ∈ T, i ≤ x := fun i hi => (eq_or_ne i x).elim (·.le)
      (fun ne => (last i hi ne).trans ax.le)
    exact ⟨insert y T,insert_subset hy ts,by rw [card_insert_of_notMem
      (fun hm => xy.not_ge (mx _ hm)),tl],
      tc.append (Subset.trans ts sub) at' xt (sub hy) ax xy last t,mem_insert_of_mem xt,
      mem_insert_self _ _,fun i hi ne => mx i ((mem_insert.mp hi).resolve_left ne)⟩

theorem out.witness (h : F.out V c n x y) (sub : V ⊆ F.Q)
    (hx : x ∈ V) (hy : y ∈ V) (xy : x < y) : F.Starts c V (n+2) x ∧
    ∃ T ⊆ V, T.card = n+2 ∧ F.chain c T ∧ x ∈ T ∧ y ∈ T ∧ ∀ i ∈ T, i ≠ x → y ≤ i := by
  suffices hh : ∃ T ⊆ V, T.card = n+2 ∧ F.chain c T ∧ x ∈ T ∧ y ∈ T ∧ ∀ i ∈ T, i ≠ x → y ≤ i by
    refine ⟨?_,hh⟩
    obtain ⟨T,ts,tl,tc,xt,_,first⟩ := hh
    exact ⟨T,ts,tl,tc,xt,fun i hi => (eq_or_ne i x).elim (·.ge)
      (fun ne => xy.le.trans (first i hi ne))⟩
  induction n generalizing x y with
  | zero =>
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_pair xy.ne,?_,
      by simp,by simp,?_⟩
    · intro i hi j hj k hk ij jk
      simp only [mem_insert,mem_singleton] at hi hj hk
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rcases hk with h' | h' <;> linarith
    simp_all
  | succ n ih =>
    obtain ⟨a,ha,ya,t,u⟩ := h
    obtain ⟨T,ts,tl,tc,yt,at',first⟩ := ih u hy ha ya
    have mn : ∀ i ∈ T, y ≤ i := fun i hi => (eq_or_ne i y).elim (·.ge)
      (fun ne => ya.le.trans (first i hi ne))
    exact ⟨insert x T,insert_subset hx ts,by rw [card_insert_of_notMem
      (fun hm => xy.not_ge (mn _ hm)),tl],
      tc.prepend (Subset.trans ts sub) (sub hx) yt at' xy ya first t,mem_insert_self _ _,
      mem_insert_of_mem yt,fun i hi ne => mn i ((mem_insert.mp hi).resolve_left ne)⟩

theorem glue (h : F.inc V c n x y) (g : F.out V c m x y)
    (sub : V ⊆ F.Q) (hx : x ∈ V) (hy : y ∈ V) (xy : x < y) : F.Has c V (n+m+2) := by
  induction m generalizing n x y with
  | zero => exact (h.witness sub hx hy xy).1.has
  | succ m ih =>
    obtain ⟨z,hz,yz,t,u⟩ := g
    rw [show n + m.succ + 2 = (n+1)+m+2 by omega]
    exact ih (h.next hx xy t) u hy hz yz

theorem inc.raise (h : F.inc V c n x y) (sub : V ⊆ F.Q)
    (hx : x ∈ F.Q) (hy : y ∈ F.Q) (hz : z ∈ F.Q) (xy : x < y) (yz : y < z)
    (t : F.turn c x y z) : F.inc V c n x z := by
  cases n with
  | zero => exact inc.zero
  | succ n =>
    obtain ⟨a,ha,ax,u,g⟩ := h
    exact g.next ha ax (join (sub ha) hx hy hz ax xy yz u t).1

theorem inc.lower (h : F.inc V c n x z) (gp : GeneralPosition S) (sub : V ⊆ F.Q)
    (hx : x ∈ F.Q) (hy : y ∈ F.Q) (hz : z ∈ F.Q) (xy : x < y) (yz : y < z)
    (t : F.turn (!c) x y z) : F.inc V c n x y := by
  cases n with
  | zero => exact inc.zero
  | succ n =>
    obtain ⟨a,ha,ax,u,g⟩ := h
    rcases turn_cases gp c (sub ha) hx hy ax xy with p | q
    · exact g.next ha ax p
    exact (u.flip (join (sub ha) hx hy hz ax xy yz q t).1).elim

theorem out.raise (h : F.out V c n y z) (sub : V ⊆ F.Q)
    (hx : x ∈ F.Q) (hy : y ∈ F.Q) (hz : z ∈ F.Q) (xy : x < y) (yz : y < z)
    (t : F.turn c x y z) : F.out V c n x z := by
  cases n with
  | zero => exact out.zero
  | succ n =>
    obtain ⟨a,ha,za,u,g⟩ := h
    exact g.next ha za (join hx hy hz (sub ha) xy yz za t u).2

theorem out.lower (h : F.out V c n x z) (gp : GeneralPosition S) (sub : V ⊆ F.Q)
    (hx : x ∈ F.Q) (hy : y ∈ F.Q) (hz : z ∈ F.Q) (xy : x < y) (yz : y < z)
    (t : F.turn (!c) x y z) : F.out V c n y z := by
  cases n with
  | zero => exact out.zero
  | succ n =>
    obtain ⟨a,ha,za,u,g⟩ := h
    rcases turn_cases gp c hy hz (sub ha) yz za with p | q
    · exact g.next ha za p
    exact (u.flip (join hx hy hz (sub ha) xy yz za t q).2).elim

end ES7.Frame
