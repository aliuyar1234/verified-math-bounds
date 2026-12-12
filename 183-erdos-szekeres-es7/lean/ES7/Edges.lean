import ES7.Pivots

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k l : ℕ} (D : Contact β n)

theorem tailLive (i j : ℕ) (g : decide (n+20 ≤ i ∧ i < j ∧ j ≤ n+24+lastIdx β) = true) :
    D.live i j := by
  obtain ⟨hi,ij,hj⟩ := of_decide_eq_true g
  have act : D.active j := .inr ⟨by omega,hj⟩
  exact ⟨.inr ⟨by omega,by omega⟩,act,D.tail_lt hi ij act⟩

theorem tailT (i j k : ℕ)
    (g : decide (n+20 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n+24+lastIdx β ∧
      (k < n+25 ∨ n+19+lastIdx β ≤ i ∨ (n+25 ≤ i ∧ k ≤ n+19+lastIdx β))) = true) : D.T i j k := by
  obtain ⟨hi,ij,jk,hk,h⟩ := of_decide_eq_true g
  have a : D.active j := .inr ⟨by omega,by omega⟩
  have b : D.active k := .inr ⟨by omega,hk⟩
  rw [D.orient (show D.earlier i j from D.tail_lt hi ij a)
    (show D.earlier j k from D.tail_lt (by omega) jk b),D.tailEq hi,D.tailEq (by omega),D.tailEq (by omega)]
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem lastExists : ∃ i < n+20, D.lastAt i := by
  obtain ⟨i,hi,ai,pi⟩ := D.W_onto D.last
  exact ⟨i,hi,ai,hi,pi⟩

theorem lastUsed (i : ℕ) (g : decide (i < 20) = true) (h : D.lastAt i) : i ∈ D.names :=
  D.lowActive h.1 (of_decide_eq_true g)

theorem lastNo (i j : ℕ) (g : decide (j < n+20) = true) (h : D.lastAt i) (l : D.live i j) :
    False := (lt_of_eq_of_lt h.2.2.symm l.2.2).not_ge (D.mx _ (D.W_mem l.2.1 (of_decide_eq_true g)))

theorem lastEdge (h : D.lastAt i) (lo : n+20 ≤ j) (hi : j ≤ n+24+lastIdx β) : D.live i j := by
  have a : D.active j := .inr ⟨by omega,hi⟩
  exact ⟨h.1,a,h.2.2.trans_lt (D.later a lo)⟩

theorem lastT (i j k : ℕ) (g : decide (n+20 ≤ j ∧ j < k ∧ k < n+25) = true) (h : D.lastAt i) :
    D.T i j k := by
  obtain ⟨lj,jk,hk⟩ := of_decide_eq_true g
  have e := D.lastEdge h lj (by omega)
  have f := D.lastEdge h (show n+20 ≤ k by omega) (by omega)
  rw [D.orient e.2.2 (show D.earlier j k from D.tail_lt lj jk f.2.1),
    h.2.2,D.tailEq lj,D.tailEq (by omega)]
  exact D.cups _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem fallT (i j k : ℕ)
    (g : decide (j = n+25 ∧ j < k ∧ k ≤ n+24+lastIdx β) = true) (h : D.lastAt i) :
    ¬ D.T i j k := by
  obtain ⟨rfl,jk,hk⟩ := of_decide_eq_true g
  have e := D.lastEdge h (show n+20 ≤ n+25 by omega) (by omega)
  have f := D.lastEdge h (show n+20 ≤ k by omega) hk
  have lt := D.tail_lt (show n+20 ≤ n+25 by omega) jk f.2.1
  rw [D.orient e.2.2 (show D.earlier _ _ from lt),h.2.2,
    show D.p (n+25) = D.q 6 from D.qEq (i := 6) (by decide)]
  rw [show D.p (n+25) = D.q 6 from D.qEq (i := 6) (by decide)] at lt
  exact fun t => t.flip (D.fall _ (D.inQ f.2.1) lt)

theorem lastRank (i j r : ℕ)
    (g : decide (n+20 ≤ j ∧ j < n+25 ∧ r = j-(n+19)) = true)
    (h : D.lastAt i) (u : D.I true i j r) : False := by
  obtain ⟨lo,hi,rfl⟩ := of_decide_eq_true g
  have rank := u.2
  rw [h.2.2,D.tailEq lo] at rank
  have b := D.seg 0 (.inl rfl)
  have lt := b.upper D.avoid D.coreQ (i := 0) (j := j-(n+19)) (r := j-(n+19))
    (by omega) (by omega) (by simpa using rank)
  exact lt.false

abbrev keptId (β : Bool) (n i : ℕ) :=
  ((n+20 ≤ i ∧ i < n+25) ∨ n+19+lastIdx β < i) ∧ i ≤ n+24+lastIdx β

theorem keptActive (h : keptId β n i) : D.active i := by
  have b := lim (β := β)
  unfold keptId at h
  exact .inr ⟨by omega,h.2⟩

theorem keptEdge (a : keptId β n i) (b : keptId β n j) (lt : i < j) : D.live i j := by
  have lim' := lim (β := β)
  have ai := D.keptActive a
  have aj := D.keptActive b
  unfold keptId at a
  exact ⟨ai,aj,D.tail_lt (by omega) lt aj⟩

set_option synthInstance.maxSize 2048 in
theorem kept6 (a b d e f g : ℕ)
    (h : decide (keptId β n a ∧ keptId β n b ∧ keptId β n d ∧ keptId β n e ∧
      keptId β n f ∧ keptId β n g ∧ a < b ∧ b < d ∧ d < e ∧ e < f ∧ f < g) = true)
    (u : D.T a b d) (v : D.T b d e) (x : D.T d e f) (y : D.T e f g) : False := by
  obtain ⟨ha,hb,hd,he,hf,hg,ab,bd,de,ef,fg⟩ := of_decide_eq_true h
  have l1 := D.keptEdge ha hb ab
  have l2 := D.keptEdge hb hd bd
  have l3 := D.keptEdge hd he de
  have l4 := D.keptEdge he hf ef
  have l5 := D.keptEdge hf hg fg
  have p : D.F.Path6 true (D.p a) (D.p b) (D.p d) (D.p e) (D.p f) (D.p g) :=
    ⟨D.inQ l1.1,D.inQ l2.1,D.inQ l3.1,D.inQ l4.1,D.inQ l5.1,D.inQ l5.2.1,
      l1.2.2,l2.2.2,l3.2.2,l4.2.2,l5.2.2,D.read true l1 l2 u,D.read true l2 l3 v,
      D.read true l3 l4 x,D.read true l4 l5 y⟩
  exact D.w.bal.2 true (p.toEnd (D.inK l1.1 ha.1) (D.inK l2.1 hb.1) (D.inK l3.1 hd.1)
    (D.inK l4.1 he.1) (D.inK l5.1 hf.1) (D.inK l5.2.1 hg.1)).has

theorem highRank (j : ℕ) (g : decide (20 ≤ j ∧ j < n+20) = true) :
    ∃ i < n+20, D.I true i j 3 := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true g
  obtain ⟨U,sub,sz,ch,ju,mx⟩ := (mem_high.mp (D.high_mem lo hi)).2
  obtain ⟨x,a,b,d,e,p,rfl⟩ := unpack5 (Subset.trans sub D.WQ) sz ch
  have eq := (p.span.2.2 _ ju).2.antisymm (mx _ p.span.2.1)
  subst e
  obtain ⟨i,li,ai,pi⟩ := D.W_onto (sub (show d ∈ ({x,a,b,d,D.p j} : Finset ℝ) by simp))
  have mem : ∀ t ∈ ({x,a,b,d,D.p j} : Finset ℝ), t ∈ D.core := fun _ h => D.Wcore (sub h)
  refine ⟨i,li,⟨ai,.inr ⟨lo,by omega⟩,pi.trans_lt p.lef⟩,?_⟩
  rw [pi]
  exact ((inc.zero.next (mem x (by simp)) p.lab p.tabd).next (mem a (by simp)) p.lbd p.tbde).next
    (mem b (by simp)) p.lde p.tdef

theorem specRank (j : ℕ) (g : decide (special β n j) = true) :
    ∃ i < n+20, D.I true i j 4 := by
  obtain ⟨x,hx,a,ha,b,hb,d,hd,f,hf,p,q⟩ := D.shared
  obtain ⟨i,li,ai,pi⟩ := D.W_onto hf
  have sp := of_decide_eq_true g
  unfold special at sp
  have bb := lim (β := β)
  have path : D.F.Path6 true x a b d f (D.p j) := by
    rw [D.tailEq (by omega)]
    rcases sp.2 with rfl | lt
    · rw [show n+25-(n+19) = 6 by omega]
      exact p
    have e : β = true := by cases β <;> simp [lastIdx] at lt ⊢; omega
    rw [e] at lt
    change j < n+19+8 at lt
    rcases (show j = n+26 ∨ j = n+25 by omega) with rfl | rfl
    · rw [show n+26-(n+19) = 7 by omega]
      exact q e
    rw [show n+25-(n+19) = 6 by omega]
    exact p
  refine ⟨i,li,⟨ai,.inr ⟨by omega,by omega⟩,pi.trans_lt path.lfg⟩,?_⟩
  rw [pi]
  exact (((inc.zero.next (D.Wcore hx) p.lab p.tabd).next (D.Wcore ha) p.lbd p.tbde).next
    (D.Wcore hb) p.lde p.tdef).next (D.Wcore hd) p.lef path.tefg

end ES7.Contact
