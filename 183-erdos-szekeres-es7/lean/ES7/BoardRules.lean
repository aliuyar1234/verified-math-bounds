import ES7.Board

noncomputable section
namespace ES7.Board
open Finset Frame
variable (D : Board)

def I (c : Bool) (i j r : ℕ) := D.live i j ∧ D.F.inc D.core (D.colr c) r (D.p i) (D.p j)
def O (c : Bool) (i j r : ℕ) := D.live i j ∧ D.F.out D.K (D.colr c) r (D.p i) (D.p j)
def pred (c : Bool) (i j k r : ℕ) := D.I c i j r ∧ D.live j k ∧ D.sign c i j k
def A (c : Bool) (i j k : ℕ) := D.live i j ∧ D.live j k ∧
  ∃ x ∈ D.core, D.F.Path4 (D.colr c) (D.p i) x (D.p j) (D.p k)
def E (c : Bool) (i k : ℕ) := ∃ x y, D.F.Path4 (D.colr c) (D.p i) x y (D.p k)

theorem pI (c : Bool) (i j k r : ℕ) (u : D.pred c i j k r) : D.I c i j r := u.1
theorem pL (c : Bool) (i j k r : ℕ) (u : D.pred c i j k r) : D.live j k := u.2.1
theorem pT (c : Bool) (i j k r : ℕ) (u : D.pred c i j k r) : D.sign c i j k := u.2.2
theorem baseI (c : Bool) (i j : ℕ) (h : D.live i j) : D.I c i j 0 := ⟨h,inc.zero⟩
theorem baseO (c : Bool) (i j : ℕ) (h : D.live i j) : D.O c i j 0 := ⟨h,out.zero⟩
theorem liveI (c : Bool) (i j r : ℕ) (h : D.I c i j r) : D.live i j := h.1
theorem liveO (c : Bool) (i j r : ℕ) (h : D.O c i j r) : D.live i j := h.1
theorem downI (c : Bool) (i j r : ℕ) (h : D.I c i j (r+1)) : D.I c i j r := ⟨h.1,h.2.shrink⟩
theorem downO (c : Bool) (i j r : ℕ) (h : D.O c i j (r+1)) : D.O c i j r := ⟨h.1,h.2.shrink⟩

theorem limit (c : Bool) (i j r s : ℕ) (h : decide (r+s = 4) = true)
    (u : D.I c i j r) (v : D.O c i j s) : False := by
  have hh := glue (u.2.widen D.core_sub) v.2 D.bal.1
    (D.core_sub (D.mem u.1.1)) (D.core_sub (D.mem u.1.2.1)) u.1.2.2
  rw [of_decide_eq_true h] at hh
  exact D.bal.2 _ hh

theorem topI (c : Bool) (i j : ℕ) (h : D.I c i j 4) : False :=
  D.limit c i j 4 0 rfl h (D.baseO c i j h.1)
theorem topO (c : Bool) (i j : ℕ) (h : D.O c i j 4) : False :=
  D.limit c i j 0 4 rfl (D.baseI c i j h.1) h

theorem growI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c j k (r+1) :=
  ⟨g,h.2.next (D.mem h.1.1) h.1.2.2 (D.read c h.1 g t)⟩

theorem growO (c : Bool) (i j k r : ℕ) (h : D.O c j k r) (g : D.live i j)
    (t : D.sign c i j k) : D.O c i j (r+1) :=
  ⟨g,h.2.next (D.core_sub (D.mem h.1.2.1)) h.1.2.2 (D.read c g h.1 t)⟩

theorem raiseI (c : Bool) (i j k r : ℕ) (h : D.I c i j r) (g : D.live j k)
    (t : D.sign c i j k) : D.I c i k r :=
  ⟨D.trans _ _ _ h.1 g,h.2.raise (Subset.trans D.core_sub D.bal.1) (D.inQ h.1.1)
    (D.inQ g.1) (D.inQ g.2.1) h.1.2.2 g.2.2 (D.read c h.1 g t)⟩

theorem lowerI (c : Bool) (i j k r : ℕ) (h : D.I c i k r) (l : D.live i j)
    (g : D.live j k) (t : D.sign (!c) i j k) : D.I c i j r := by
  have v := D.read (!c) l g t
  rw [colr_flip] at v
  exact ⟨l,h.2.lower D.gp (Subset.trans D.core_sub D.bal.1)
    (D.inQ l.1) (D.inQ g.1) (D.inQ g.2.1) l.2.2 g.2.2 v⟩

theorem hasPred (c : Bool) (j k r : ℕ) (g : decide (j < 35) = true)
    (h : D.I c j k (r+1)) : ∃ i < 35, D.pred c i j k r := by
  obtain ⟨l,x,hx,xj,t,u⟩ := h
  have xw := D.core_early hx (xj.le.trans (D.mx _ (D.low_mem l.1 (of_decide_eq_true g))))
  have xi := D.at_index xw
  have live : D.live (D.index x) j :=
    ⟨.inl (mem_image_of_mem _ xw),l.1,xi.trans_lt xj⟩
  rw [← xi] at u t
  exact ⟨_,(D.fits xw).1,⟨live,u⟩,l,D.write c live l t⟩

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
  rw [colr_flip] at q
  exact clash54 D.avoid (show D.F.Path5 (D.colr c) (D.p i) x (D.p j) (D.p k) (D.p l) from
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

end ES7.Board
