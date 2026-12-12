import ES7.Names

noncomputable section
namespace ES7.Contact
open Finset Frame
variable {β : Bool} {n : ℕ} (D : Contact β n) {i j k l : ℕ}

theorem trans (i j k : ℕ) (a : D.live i j) (b : D.live j k) : D.live i k :=
  ⟨a.1,b.2.1,lt_trans a.2.2 b.2.2⟩

theorem reverse_lt (hi : D.active i) (hj : D.active j) (ne : i ≠ j) (h : ¬ D.earlier i j) :
    D.earlier j i := (le_of_not_gt h).lt_of_ne (fun eq => ne (D.inj hi hj eq.symm))

def raw (i j k : ℕ) : Prop :=
  let a := D.p i
  let b := D.p j
  let d := D.p k
  let lo := min a (min b d)
  let hi := max a (max b d)
  D.F.turn true lo (a+b+d-lo-hi) hi

def T (i j k : ℕ) : Prop :=
  if i ≤ j then
    if j ≤ k then D.raw i j k else if i ≤ k then D.raw i k j else D.raw k i j
  else
    if i ≤ k then D.raw j i k else if j ≤ k then D.raw j k i else D.raw k j i

theorem raw12 (i j k : ℕ) : D.raw i j k = D.raw j i k := by
  unfold raw
  simp only [min_left_comm (D.p i) (D.p j),max_left_comm (D.p i) (D.p j),add_comm (D.p i) (D.p j)]

theorem raw23 (i j k : ℕ) : D.raw i j k = D.raw i k j := by
  unfold raw
  simp only [min_comm (D.p j) (D.p k),max_comm (D.p j) (D.p k),add_right_comm (D.p i) (D.p j)]

theorem raw_eq (i j k : ℕ) : D.T i j k = D.raw i j k := by
  unfold T
  split
  · split
    · rfl
    split
    · exact D.raw23 _ _ _
    exact (D.raw12 _ _ _).trans (D.raw23 _ _ _)
  split
  · exact D.raw12 _ _ _
  split
  · exact (D.raw23 _ _ _).trans (D.raw12 _ _ _)
  exact (D.raw12 _ _ _).trans ((D.raw23 _ _ _).trans (D.raw12 _ _ _))

theorem orient (ij : D.earlier i j) (jk : D.earlier j k) :
    D.T i j k = D.F.turn true (D.p i) (D.p j) (D.p k) := by
  rw [raw_eq]
  unfold earlier at *
  simp only [raw,min_eq_left ij.le,min_eq_left jk.le,max_eq_right jk.le,max_eq_right (ij.trans jk).le]
  ring_nf

def sign (c : Bool) (i j k : ℕ) := if c then D.T i j k else ¬ D.T i j k

theorem read (c : Bool) (h : D.live i j) (g : D.live j k) (t : D.sign c i j k) :
    D.F.turn c (D.p i) (D.p j) (D.p k) := by
  unfold sign at t
  rw [D.orient h.2.2 g.2.2] at t
  cases c
  · exact (turn_cases D.gp true (D.inQ h.1) (D.inQ g.1) (D.inQ g.2.1) h.2.2 g.2.2).resolve_left t
  exact t

theorem write (c : Bool) (h : D.live i j) (g : D.live j k)
    (t : D.F.turn c (D.p i) (D.p j) (D.p k)) : D.sign c i j k := by
  unfold sign
  rw [D.orient h.2.2 g.2.2]
  cases c
  · exact fun u => Frame.turn.flip u t
  exact t

def I (c : Bool) (i j r : ℕ) := D.live i j ∧ D.F.inc D.core c r (D.p i) (D.p j)
def A (c : Bool) (i j k : ℕ) := D.live i j ∧ D.live j k ∧
  ∃ x ∈ D.core, D.F.Path4 c (D.p i) x (D.p j) (D.p k)
def E (c : Bool) (i k : ℕ) := ∃ x y, D.F.Path4 c (D.p i) x y (D.p k)

theorem baseI (c : Bool) (i j : ℕ) (h : D.live i j) : D.I c i j 0 := ⟨h,inc.zero⟩
theorem liveI (c : Bool) (i j r : ℕ) (h : D.I c i j r) : D.live i j := h.1
theorem downI (c : Bool) (i j r : ℕ) (h : D.I c i j (r+1)) : D.I c i j r := ⟨h.1,h.2.shrink⟩
theorem growI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c j k (r+1) :=
  ⟨g,h.2.next (D.mem h.1.1) h.1.2.2 (D.read c h.1 g t)⟩

theorem raiseI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c i k r :=
  ⟨D.trans _ _ _ h.1 g,h.2.raise D.coreQ (D.inQ h.1.1)
    (D.inQ g.1) (D.inQ g.2.1) h.1.2.2 g.2.2 (D.read c h.1 g t)⟩

theorem lowerI (c : Bool) (i j k r : ℕ) (h : D.I c i k r) (l : D.live i j)
    (g : D.live j k) (t : D.sign (!c) i j k) : D.I c i j r := by
  have v := D.read (!c) l g t
  exact ⟨l,h.2.lower D.gp D.coreQ
    (D.inQ l.1) (D.inQ g.1) (D.inQ g.2.1) l.2.2 g.2.2 v⟩

theorem four (c : Bool) (i j k l : ℕ)
    (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.A c i k l :=
  ⟨D.trans _ _ _ a b,d,D.p j,D.mem b.1,D.inQ a.1,D.inQ b.1,D.inQ d.1,D.inQ d.2.1,
    a.2.2,b.2.2,d.2.2,D.read c a b u,D.read c b d v⟩

theorem fourLive (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.live i j := a.1

theorem fourI (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.I c j k 2 := by
  obtain ⟨l,g,x,hx,p⟩ := a
  exact ⟨g,(inc.zero.next (D.mem l.1) p.lab p.tabd).next hx p.lbd p.tbde⟩

theorem fourT (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.sign c i j k := by
  obtain ⟨l,g,x,_,p⟩ := a
  exact D.write c l g (join p.ma p.mb p.md p.me p.lab p.lbd p.lde p.tabd p.tbde).2

theorem fourE (c : Bool) (i j k : ℕ) (a : D.A c i j k) : D.E c i k := by
  obtain ⟨_,_,x,_,p⟩ := a
  exact ⟨x,_,p⟩

theorem polygon (c : Bool) (i j k l : ℕ)
    (u : D.A c i j k) (d : D.live k l) (v : D.sign c j k l) (w : D.E (!c) i l) : False := by
  obtain ⟨_,b,x,_,p⟩ := u
  obtain ⟨y,z,q⟩ := w
  exact clash54 D.avoid (show D.F.Path5 c (D.p i) x (D.p j) (D.p k) (D.p l) from
    ⟨p.ma,p.mb,p.md,p.me,D.inQ d.2.1,p.lab,p.lbd,p.lde,d.2.2,p.tabd,p.tbde,D.read c b d v⟩) q

theorem packet0 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c i k l) : D.sign c i j l := by
  have t := skip_right (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c (D.trans i j k a b) d v)
  exact D.write c a (D.trans j k l b d) t

theorem packet1 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i j l := by
  have t := join (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c b d v)
  exact D.write c a (D.trans j k l b d) t.1

theorem packet2 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j k) (v : D.sign c j k l) : D.sign c i k l := by
  have t := join (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a b u) (D.read c b d v)
  exact D.write c (D.trans i j k a b) d t.2

theorem packet3 (c : Bool) (i j k l : ℕ) (a : D.live i j) (b : D.live j k) (d : D.live k l)
    (u : D.sign c i j l) (v : D.sign c j k l) : D.sign c i k l := by
  have t := skip_left (D.inQ a.1) (D.inQ b.1) (D.inQ d.1) (D.inQ d.2.1) a.2.2 b.2.2 d.2.2
    (D.read c a (D.trans j k l b d) u) (D.read c b d v)
  exact D.write c (D.trans i j k a b) d t


def B (i j k : ℕ) := D.live i j ∧ D.live j k ∧ ∃ x ∈ D.core, ∃ y ∈ D.core,
  D.F.Path5 true (D.p i) x y (D.p j) (D.p k)
def C (i k : ℕ) := D.live i k ∧ ∃ x y z u, D.F.Path6 true (D.p i) x y z u (D.p k)

theorem five (i j k l : ℕ) (u : D.A true i j k) (v : D.live k l)
    (t : D.T j k l) : D.B i k l := by
  obtain ⟨a,b,x,hx,p⟩ := u
  exact ⟨D.trans _ _ _ a b,v,x,hx,_,D.mem b.1,p.ma,p.mb,p.md,p.me,D.inQ v.2.1,
    p.lab,p.lbd,p.lde,v.2.2,p.tabd,p.tbde,D.read true b v t⟩

theorem fiveLive (i j k : ℕ) (u : D.B i j k) : D.live i j := u.1
theorem fiveI (i j k : ℕ) (u : D.B i j k) : D.I true j k 3 := by
  obtain ⟨a,b,x,hx,y,hy,p⟩ := u
  exact ⟨b,((inc.zero.next (D.mem a.1) p.lab p.tabd).next hx p.lbd p.tbde).next hy p.lde p.tdef⟩
theorem fiveT (i j k : ℕ) (u : D.B i j k) : D.T i j k := by
  obtain ⟨a,b,x,hx,y,hy,p⟩ := u
  exact D.write true a b (p.chain _ (by simp) _ (by simp) _ (by simp) a.2.2 b.2.2)

theorem six (i j k l : ℕ) (u : D.B i j k) (v : D.live k l)
    (t : D.T j k l) : D.C i l := by
  obtain ⟨a,b,x,_,y,_,p⟩ := u
  exact ⟨D.trans _ _ _ a (D.trans _ _ _ b v),x,y,_,_,p.ma,p.mb,p.md,p.me,p.mf,D.inQ v.2.1,
    p.lab,p.lbd,p.lde,p.lef,v.2.2,p.tabd,p.tbde,p.tdef,D.read true b v t⟩
theorem sixLive (i k : ℕ) (u : D.C i k) : D.live i k := u.1
theorem sixT (i j k : ℕ) (u : D.C i k) (a : D.live i j) (b : D.live j k) : D.T i j k := by
  obtain ⟨_,_,_,_,_,p⟩ := u
  exact D.write true a b (p.inside D.gp D.avoid (D.inQ b.1) a.2.2 b.2.2)

end ES7.Contact
