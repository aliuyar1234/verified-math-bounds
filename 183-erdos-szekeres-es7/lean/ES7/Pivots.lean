import ES7.Extended

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n i j k l : ℕ} (D : Contact β n)

/-- A finite family of pairwise comparable sets has a greatest member. -/
private theorem strongest (P : ℕ → Prop) (A : ℕ → ℕ → Prop)
    (bound : ∀ i, P i → i < l) (non : ∃ i, P i)
    (cmp : ∀ i j, P i → P j → i < j →
      (∀ k, A i k → A j k) ∨ (∀ k, A j k → A i k)) :
    ∃ i, P i ∧ ∀ j, P j → ∀ k, A j k → A i k := by
  classical
  have cmp' : ∀ i j, P i → P j → (∀ k, A i k → A j k) ∨ (∀ k, A j k → A i k) := by
    intro i j hi hj
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact cmp i j hi hj lt
    · exact .inl fun _ h => h
    exact (cmp j i hj hi lt).symm
  have go : ∀ T : Finset ℕ, (∀ i ∈ T, P i) → T.Nonempty →
      ∃ i ∈ T, ∀ j ∈ T, ∀ k, A j k → A i k := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T _ ih =>
      intro sub _
      have sx := sub x (mem_insert_self _ _)
      rcases T.eq_empty_or_nonempty with rfl | ne
      · exact ⟨x,by simp,by simp⟩
      obtain ⟨y,hy,best⟩ := ih (fun _ h => sub _ (mem_insert_of_mem h)) ne
      rcases cmp' x y sx (sub y (mem_insert_of_mem hy)) with first | last
      · refine ⟨y,mem_insert_of_mem hy,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | jt
        · exact first
        exact best j jt
      refine ⟨x,mem_insert_self _ _,?_⟩
      intro j hj k hk
      rcases mem_insert.mp hj with rfl | jt
      · exact hk
      exact last k (best j jt k hk)
  obtain ⟨i,hi⟩ := non
  have mem : ∀ j, P j → j ∈ (Finset.range l).filter P :=
    fun j hj => mem_filter.mpr ⟨mem_range.mpr (bound j hj),hj⟩
  obtain ⟨u,hu,good⟩ := go _ (fun _ h => (mem_filter.mp h).2) ⟨i,mem i hi⟩
  exact ⟨u,(mem_filter.mp hu).2,fun j hj => good j (mem j hj)⟩

def pivot (c : Bool) (j r i : ℕ) :=
  D.I c i j r ∧ ∀ k, D.I c j k (r+1) → D.sign c i j k
def down (j r k : ℕ) :=
  D.O j k r ∧ ∀ i, D.O i j (r+1) → (r = 0 → ¬ red β n j) → ¬ D.T i j k

theorem pivotI (c : Bool) (j r i : ℕ) (u : D.pivot c j r i) : D.I c i j r := u.1
theorem pivotT (c : Bool) (j r i k : ℕ) (u : D.pivot c j r i) (v : D.I c j k (r+1)) :
    D.sign c i j k := u.2 k v
theorem downRank (j r k : ℕ) (u : D.down j r k) : D.O j k r := u.1
theorem downTurn (j r k i : ℕ) (g : decide (r = 0 → ¬ red β n j) = true)
    (u : D.down j r k) (v : D.O i j (r+1)) : ¬ D.T i j k :=
  u.2 i v (of_decide_eq_true g)

private theorem compareIn (c : Bool) (g : D.live i j) (h : D.live l j) (il : D.p i < D.p l) :
    (∀ k, D.live j k → D.sign c i j k → D.sign c l j k) ∨
    (∀ k, D.live j k → D.sign c l j k → D.sign c i j k) := by
  rcases turn_cases D.gp c (D.inQ g.1) (D.inQ h.1) (D.inQ h.2.1) il h.2.2 with pos | neg
  · right
    intro k b t
    exact D.write c g b (join (D.inQ g.1) (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1)
      il h.2.2 b.2.2 pos (D.read c h b t)).2
  left
  intro k b t
  rcases turn_cases D.gp c (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1) h.2.2 b.2.2 with p | q
  · exact D.write c h b p
  exact ((D.read c g b t).flip (join (D.inQ g.1) (D.inQ h.1) (D.inQ b.1) (D.inQ b.2.1)
    il h.2.2 b.2.2 neg q).2).elim

private theorem compareOut (g : D.live j k) (h : D.live j l) (kl : D.p k < D.p l) :
    (∀ i, D.live i j → ¬ D.T i j k → ¬ D.T i j l) ∨
    (∀ i, D.live i j → ¬ D.T i j l → ¬ D.T i j k) := by
  rcases turn_cases D.gp false (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1) g.2.2 kl with pos | neg
  · left
    intro i b t
    exact D.write false b h (join (D.inQ b.1) (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1)
      b.2.2 g.2.2 kl (D.read false b g t) pos).1
  right
  intro i b t u
  exact t (D.write true b h (join (D.inQ b.1) (D.inQ g.1) (D.inQ g.2.1) (D.inQ h.2.1)
    b.2.2 g.2.2 kl (D.read true b g u) neg).1)

theorem attainable (c : Bool) (j k r : ℕ) (u : D.I c j k (r+1)) :
    ∃ i, D.I c i j r ∧ D.sign c i j k := by
  obtain ⟨g,x,hx,xj,t,h⟩ := u
  obtain ⟨i,_,ai,eq⟩ := D.onto hx
  rw [← eq] at t h xj
  have ij : D.live i j := ⟨ai,g.1,xj⟩
  exact ⟨i,⟨ij,h⟩,D.write c ij g t⟩

theorem choosePivot (c : Bool) (j r : ℕ) (h : ∃ i, D.I c i j r) :
    ∃ i < n+25+lastIdx β, D.pivot c j r i := by
  let A := fun i k => D.live j k ∧ D.sign c i j k
  have bound : ∀ i, D.I c i j r → i < n+25+lastIdx β := by
    intro i u
    have := D.range u.1.1
    omega
  have cmp : ∀ i l, D.I c i j r → D.I c l j r → i < l →
      (∀ k, A i k → A l k) ∨ (∀ k, A l k → A i k) := by
    intro i l u v il
    rcases lt_trichotomy (D.p i) (D.p l) with lt | eq | gt
    · exact (D.compareIn c u.1 v.1 lt).imp (fun f k a => ⟨a.1,f k a.1 a.2⟩)
        (fun f k a => ⟨a.1,f k a.1 a.2⟩)
    · exact (il.ne (D.inj u.1.1 v.1.1 eq)).elim
    exact (D.compareIn c v.1 u.1 gt).symm.imp (fun f k a => ⟨a.1,f k a.1 a.2⟩)
      (fun f k a => ⟨a.1,f k a.1 a.2⟩)
  obtain ⟨i,hi,good⟩ := strongest _ A bound h cmp
  refine ⟨i,bound i hi,hi,?_⟩
  intro k u
  obtain ⟨l,v,t⟩ := D.attainable _ _ _ _ u
  exact (good l v k ⟨u.1,t⟩).2

theorem succO (j r i : ℕ) (h : D.O i j (r+1)) (ok : r = 0 → ¬ red β n j) :
    ∃ k, D.O j k r ∧ ¬ D.T i j k := by
  rw [O] at h
  exact h.2.resolve_left (fun bad => ok bad.1 bad.2)

theorem chooseDown (j r i : ℕ) (g : decide (r = 0 → ¬ red β n j) = true) (h : D.O i j (r+1)) :
    ∃ k < n+25+lastIdx β, D.down j r k := by
  let A := fun k i => D.live i j ∧ ¬ D.T i j k
  have bound : ∀ k, D.O j k r → k < n+25+lastIdx β := by
    intro k u
    have := D.range (D.liveO _ _ _ u).2.1
    omega
  have cmp : ∀ k l, D.O j k r → D.O j l r → k < l →
      (∀ i, A k i → A l i) ∨ (∀ i, A l i → A k i) := by
    intro k l u v kl
    have a := D.liveO _ _ _ u
    have b := D.liveO _ _ _ v
    rcases lt_trichotomy (D.p k) (D.p l) with lt | eq | gt
    · exact (D.compareOut a b lt).imp (fun f i e => ⟨e.1,f i e.1 e.2⟩)
        (fun f i e => ⟨e.1,f i e.1 e.2⟩)
    · exact (kl.ne (D.inj a.2.1 b.2.1 eq)).elim
    exact (D.compareOut b a gt).symm.imp (fun f i e => ⟨e.1,f i e.1 e.2⟩)
      (fun f i e => ⟨e.1,f i e.1 e.2⟩)
  obtain ⟨l,u,_⟩ := D.succO _ _ _ h (of_decide_eq_true g)
  obtain ⟨k,hk,good⟩ := strongest _ A bound ⟨l,u⟩ cmp
  refine ⟨k,bound k hk,hk,?_⟩
  intro i v ok
  obtain ⟨l,w,t⟩ := D.succO _ _ _ v ok
  exact (good l w i ⟨D.liveO _ _ _ v,t⟩).2

end ES7.Contact
