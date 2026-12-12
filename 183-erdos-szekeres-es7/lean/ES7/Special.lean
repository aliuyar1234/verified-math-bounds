import ES7.Saturated

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k l : ℕ} (D : Contact β n)

theorem noExt (i j k : ℕ) (u : D.I true i j 4) (g : D.live j k) (t : D.T i j k) : False :=
  D.topI true j k (D.growI true i j k 4 u g t)

theorem third (i j k : ℕ)
    (guard : decide (special β n i ∧ red β n k ∧ n+20 ≤ j ∧ j < k ∧ k ≤ n+24+lastIdx β) = true)
    (u : D.I true i j 3) (t : D.T i j k) : False := by
  obtain ⟨sp,r,h⟩ := of_decide_eq_true guard
  have g := D.tailLive j k (decide_eq_true h)
  obtain ⟨a,b,hb,bi,t1,x,hx,xb,t2,y,hy,yx,t3,_⟩ := u
  have p : D.F.Path6 true y x b (D.p i) (D.p j) (D.p k) :=
    ⟨D.coreQ hy,D.coreQ hx,D.coreQ hb,D.inQ a.1,D.inQ g.1,D.inQ g.2.1,
     yx,xb,bi,a.2.2,g.2.2,t3,t2,t1,D.read true a g t⟩
  exact D.w.third_last D.gp D.avoid p (D.inR g.2.1 r) (D.specialEnds sp)

theorem twoSlots (h : β = true) : lastIdx β = 8 := by rw [h]; rfl

theorem specialLink (s : special β n j) (h : β = true) :
    ∃ k, D.live j k ∧ D.p k ∈ D.R := by
  have e := twoSlots h
  unfold special at s
  have gj : D.live j (j+1) := D.tailLive _ _ (decide_eq_true (by omega))
  exact ⟨j+1,gj,D.inR gj.2.1 (.inr ⟨by omega,by omega⟩)⟩

theorem highSpecial (i j k : ℕ)
    (guard : decide (β = true ∧ 20 ≤ i ∧ i < j ∧ j < n+20 ∧ special β n k) = true)
    (u : D.I true j k 4) : D.T i j k := by
  obtain ⟨h,lo,ij,hi,s⟩ := of_decide_eq_true guard
  have a : D.live i j := ⟨.inr ⟨lo,by omega⟩,u.1.1,D.high_lt lo ij hi⟩
  obtain ⟨l,g,lr⟩ := D.specialLink s h
  by_contra hn
  have t := D.read false a u.1 hn
  have q := D.read false u.1 g (D.noExt _ _ _ u g)
  obtain ⟨z,hz,lz,tz⟩ := D.w.no_prepend D.gp D.avoid lr (D.inQ g.1) g.2.2
  have o := ((out.zero.next (D.w.bal.1 hz) lz tz).next (D.inQ g.2.1) g.2.2 q).next
    (D.inQ g.1) u.1.2.2 t
  exact D.capStops lo (by omega) (.inl hi) a o

theorem transferRank (i a b : ℕ) (guard : decide
    (β = true ∧ i < n+20 ∧ a = n+25 ∧ b = n+26) = true)
    (u : D.I true i b 4) : D.I true i a 4 := by
  obtain ⟨h,hi,rfl,rfl⟩ := of_decide_eq_true guard
  have e := twoSlots h
  have ab := D.tailLive (n+25) (n+26) (decide_eq_true (by omega))
  have bz := D.tailLive (n+26) (n+27) (decide_eq_true (by omega))
  have ia : D.live i (n+25) := ⟨u.1.1,ab.1,D.early_late u.1.1 ab.1 (by omega) (by omega)⟩
  have neg : ¬ D.T i (n+25) (n+26) := by
    intro pos
    have t := D.tailT (n+25) (n+26) (n+27) (decide_eq_true (by omega))
    exact D.noExt _ _ _ u bz (D.packet2 true _ _ _ _ ia ab bz pos t)
  exact D.lowerI true _ _ _ _ u ia ab neg

def span (i : ℕ) := D.active i ∧ i < n+20 ∧
  ∃ a ∈ D.W, ∃ b ∈ D.W, ∃ d ∈ D.W, ∃ f ∈ D.W,
    D.F.Path6 true (D.p i) a b d f (D.q 7)

theorem spanExists (g : decide (β = true) = true) : ∃ i < n+20, D.span i := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,f,hf,_,p⟩ := D.shared
  obtain ⟨i,hi,ai,pi⟩ := D.W_onto hx
  exact ⟨i,hi,ai,hi,a,ha,b,hb,d,hd,f,hf,by rw [pi]; exact p (of_decide_eq_true g)⟩

theorem spanUsed (i : ℕ) (g : decide (i < 20) = true) (h : D.span i) : i ∈ D.names :=
  D.lowActive h.1 (of_decide_eq_true g)

theorem spanT (i j b : ℕ) (guard : decide (β = true ∧ b = n+26 ∧ j < b) = true)
    (h : D.span i) (l : D.live i j) : D.T i j b := by
  obtain ⟨ht,rfl,jb⟩ := of_decide_eq_true guard
  have e := twoSlots ht
  have b' : D.active (n+26) := .inr ⟨by omega,by omega⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := h
  have g : D.live j (n+26) := ⟨l.2.1,b',D.early_late l.2.1 b' jb (by omega)⟩
  apply D.write true l g
  have eq : D.p (n+26) = D.q 7 := D.qEq (i := 7) (by decide)
  rw [← eq] at p
  exact p.inside D.gp D.avoid (D.inQ l.2.1) l.2.2 g.2.2

theorem spanTail (i j b : ℕ) (guard : decide (β = true ∧ b = n+26 ∧ n+20 ≤ j ∧ j < b) = true)
    (h : D.span i) : D.T i j b := by
  obtain ⟨ht,e,lo,jb⟩ := of_decide_eq_true guard
  have up := twoSlots ht
  have ai : D.active j := .inr ⟨by omega,by omega⟩
  exact D.spanT i j b (decide_eq_true ⟨ht,e,jb⟩) h
    ⟨h.1,ai,D.early_late h.1 ai (h.2.1.trans_le lo) lo⟩

theorem spanRank (i a : ℕ) (g : decide (β = true ∧ a = n+25) = true)
    (h : D.span i) (u : D.I true i a 2) : False := by
  obtain ⟨ht,rfl⟩ := of_decide_eq_true g
  have e := twoSlots ht
  have ab := D.tailLive (n+25) (n+26) (decide_eq_true (by omega))
  have pos := D.spanTail i (n+25) (n+26) (decide_eq_true ⟨ht,rfl,by omega,by omega⟩) h
  have u' := D.growI true i (n+25) (n+26) 2 u ab pos
  exact D.third (n+25) (n+26) (n+27)
    (decide_eq_true (by unfold special red; omega)) u'
    (D.tailT _ _ _ (decide_eq_true (by omega)))

theorem spanStep (j i a : ℕ) (g : decide (β = true ∧ a = n+25) = true)
    (h : D.span i) (u : D.I true j i 1) (t : D.T j i a) : False := by
  have ht := of_decide_eq_true g
  have e := twoSlots ht.1
  have ai : D.active a := .inr ⟨by omega,by omega⟩
  have ia : D.live i a := ⟨h.1,ai,D.early_late h.1 ai (by have := h.2.1; omega) (by omega)⟩
  exact D.spanRank i a g h (D.growI true _ _ _ _ u ia t)

theorem spanNoCap (i : ℕ) (h : D.span i) (x : ℝ) (hx : x ∈ D.core)
    (xi : x < D.p i) (u : D.F.inc D.core false 2 x (D.p i)) : False := by
  obtain ⟨ai,_,a,ha,_,_,_,_,_,_,p⟩ := h
  have t := p.before D.gp D.avoid (D.coreQ hx) xi
  have inc' := u.next hx xi t
  exact D.w.no_cap_end D.gp D.avoid _ (D.sub ha)
    ((inc'.witness D.coreQ (D.mem ai) (D.Wcore ha) p.lab).1.mono D.coreQ)

theorem spanCap (j i : ℕ) (h : D.span i) (u : D.I false j i 2) : False :=
  D.spanNoCap i h _ (D.mem u.1.1) u.1.2.2 u.2

theorem spanLow (i : ℕ) (g : decide (i < 20 ∧ lowColumn i 0 = 3) = true) (h : D.span i) : False := by
  obtain ⟨li,e⟩ := of_decide_eq_true g
  have iw := D.low_mem h.1 li
  have col := (D.fits iw).2 0 (by decide)
  rw [D.low_idx h.1 li,e] at col
  obtain ⟨x,hx,xi,_,u⟩ := ((D.col_spec (D.lowW iw) 0).2 2).mpr (by omega)
  exact D.spanNoCap i h _ (D.Wcore hx) xi u

end ES7.Contact
