import RotaGen.Resolution

/-! Rank-table rules for the two nine-label problems. Masks use three bits per
row, with row zero in the low bits. The fourth rank threshold need not be the
last threshold of the ambient matroid. -/
namespace Rota.Nine
open Resolution

def pop (s : Nat) := (s % 2) + (s / 2 % 2) + (s / 4 % 2)
def ct (s i : Nat) := pop (s >>> (3*i))
def low (s : Nat) := max (ct s 0) (max (ct s 1) (ct s 2))
def size (s : Nat) := ct s 0 + ct s 1 + ct s 2

def rainbow (s : Nat) : Bool :=
  s < 512 && ct s 0 == 1 && ct s 1 == 1 && ct s 2 == 1

def pack (x y z : Nat) : Bool :=
  rainbow x && rainbow y && rainbow z && (x ||| y ||| z) == 511

def Good (r : Nat → Nat) (x y z : Nat) : Prop :=
  3 ≤ r x ∧ 3 ≤ r y ∧ 3 ≤ r z

def Separate (r : Nat → Nat) (x y z : Nat) : Prop :=
  4 ≤ r (x ||| y) ∧ 4 ≤ r (x ||| z) ∧ 4 ≤ r (y ||| z)

structure Laws (r : Nat → Nat) : Prop where
  lower : ∀ s, low s ≤ r s
  mono : ∀ s t, s &&& t = s → r s ≤ r t
  step : ∀ s i, r (s ||| (1 <<< i)) ≤ r s + 1
  submod : ∀ s t, r (s ||| t) + r (s &&& t) ≤ r s + r t

/-- At least one of the five deletions preserves rank four. -/
def Deletions (r : Nat → Nat) : Prop :=
  ∀ s, s < 512 → size s = 5 → 4 ≤ r s →
    ∃ t, t < 512 ∧ t &&& s = t ∧ size t = 4 ∧ 4 ≤ r t

def Pivots (r : Nat → Nat) : Prop :=
  ∀ i, i < 3 → ∀ j, j = 3 ∨ j = 6 → 3 ≤ r ((7 ^^^ (1 <<< i)) ||| (1 <<< (j+i)))

def Distinct (r : Nat → Nat) : Prop :=
  4 ≤ r 63 ∧ 4 ≤ r 455 ∧ 4 ≤ r 504 ∧
  ∀ s, s < 512 → ct s 0 = ct s 1 → ct s 1 = ct s 2 →
    1 ≤ ct s 0 → ct s 0 ≤ 2 → ct s 0 + 1 ≤ r s

def BadSquare (r : Nat → Nat) := ∀ x y z, pack x y z → ¬Good r x y z
def BadPlanes (r : Nat → Nat) := ∀ x y z, pack x y z → Good r x y z → ¬Separate r x y z

/-- Each real variable has a 12-bit entry, nine mask bits and three threshold bits.
The tags above 4095 stand for lower bounds already implied by a marked row. -/
def entry (w i : Nat) := if i < 4096 then (w >>> (12*i)) % 4096 else i-4096
def mask (w i : Nat) := entry w i / 8
def level (w i : Nat) := entry w i % 8
def valn (r : Nat → Nat) (w i : Nat) : Prop := level w i ≤ r (mask w i)

def neg (i : Nat) := if i < 4096 then 1 <<< (2*i+1) else 0
def pos (i : Nat) := 1 <<< (2*i)
def valid (w i : Nat) : Bool := i < 4096 || level w i ≤ low (mask w i)

variable {v : Nat → Prop} {a b : Nat}

theorem left (h : Holds v a) : Holds v (a ||| b) := by
  obtain ⟨i,hi,hv⟩ := h
  exact ⟨i, by simp [Nat.testBit_or, hi], hv⟩

theorem right (h : Holds v b) : Holds v (a ||| b) := by
  obtain ⟨i,hi,hv⟩ := h
  exact ⟨i, by simp [Nat.testBit_or, hi], hv⟩

theorem yes (h : v a) : Holds v (pos a) := by
  refine ⟨2*a, by simp [pos, Nat.one_shiftLeft], ?_⟩
  simpa [Nat.testBit_zero, Nat.shiftRight_eq_div_pow, Nat.pow_one] using h

variable (r : Nat → Nat) (w : Nat) (L : Laws r)
include L in
theorem no (i : Nat) (hi : valid w i) (h : ¬ valn r w i) : Holds (valn r w) (neg i) := by
  by_cases e : i < 4096
  · refine ⟨2*i+1, by simp [neg, e, Nat.one_shiftLeft], ?_⟩
    rw [Nat.testBit_zero, Nat.shiftRight_eq_div_pow, Nat.pow_one, show (2*i+1)/2=i by omega,
      show (2*i+1)%2=1 by omega]
    exact h
  · simp [valid,e] at hi
    exact (h (Nat.le_trans hi (L.lower _))).elim

def follows (w a b : Nat) : Bool :=
  valid w a && level w a == level w b && mask w a &&& mask w b == mask w a

include L in
theorem monotone (a b : Nat) (e : follows w a b) :
    Holds (valn r w) (neg a ||| pos b) := by
  simp only [follows, Bool.and_eq_true, beq_iff_eq] at e
  by_cases h : valn r w a
  · apply right; apply yes
    unfold valn
    rw [← e.1.2]
    exact Nat.le_trans h (L.mono _ _ e.2)
  exact left (no r w L a e.1.1 h)

def drops (w a b i : Nat) : Bool :=
  valid w a && level w a == level w b + 1 && mask w a == (mask w b ||| (1 <<< i))

include L in
theorem grow (a b i : Nat) (e : drops w a b i) :
    Holds (valn r w) (neg a ||| pos b) := by
  simp only [drops, Bool.and_eq_true, beq_iff_eq] at e
  by_cases h : valn r w a
  · apply right; apply yes
    unfold valn at *
    rw [e.2, e.1.2] at h
    exact Nat.le_of_succ_le_succ (Nat.le_trans h (L.step _ _))
  exact left (no r w L a e.1.1 h)

def diamond (w a b c d : Nat) : Bool :=
  valid w a && valid w b && level w a == level w c && level w b + 1 == level w c &&
  level w c == level w d && mask w a == (mask w c ||| mask w d) &&
  mask w b == (mask w c &&& mask w d)

include L in
theorem square (a b c d : Nat) (e : diamond w a b c d) :
    Holds (valn r w) (neg a ||| neg b ||| pos c ||| pos d) := by
  simp only [diamond, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨va,vb⟩,ea⟩,eb⟩,ed⟩,eu⟩,ei⟩ := e
  by_cases ha : valn r w a
  · by_cases hb : valn r w b
    · by_cases hc : valn r w c
      · exact left (right (yes hc))
      apply right; apply yes
      unfold valn at *
      rw [eu] at ha
      rw [ei] at hb
      have := L.submod (mask w c) (mask w d)
      omega
    exact left (left (right (no r w L b vb hb)))
  exact left (left (left (no r w L a va ha)))

def pivotCheck (w a i j : Nat) : Bool :=
  i < 3 && (j == 3 || j == 6) && level w a == 3 &&
  mask w a == ((7 ^^^ (1 <<< i)) ||| (1 <<< (j+i)))

theorem pivot (P : Pivots r) (a i j : Nat) (e : pivotCheck w a i j) :
    Holds (valn r w) (pos a) := by
  simp only [pivotCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  apply yes
  unfold valn
  rw [e.1.2,e.2]
  exact P i e.1.1.1 j e.1.1.2

def triple (w a b c : Nat) : Bool :=
  a < 4096 && b < 4096 && c < 4096 && level w a == 3 && level w b == 3 &&
  level w c == 3 && pack (mask w a) (mask w b) (mask w c)

include L in
theorem reject (B : BadSquare r) (a b c : Nat) (e : triple w a b c) :
    Holds (valn r w) (neg a ||| neg b ||| neg c) := by
  simp only [triple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨va,vb⟩,vc⟩,ha⟩,hb⟩,hc⟩,hp⟩ := e
  by_cases x : valn r w a
  · by_cases y : valn r w b
    · apply right; apply no r w L c (by simp [valid,vc])
      intro z
      unfold valn at x y z
      rw [ha] at x
      rw [hb] at y
      rw [hc] at z
      exact B _ _ _ hp ⟨x,y,z⟩
    exact left (right (no r w L b (by simp [valid,vb]) y))
  exact left (left (no r w L a (by simp [valid,va]) x))

def distinctCheck (w a : Nat) : Bool :=
  let s := mask w a
  (((s == 63 || s == 455 || s == 504) && level w a == 4) ||
   (s < 512 && ct s 0 == ct s 1 && ct s 1 == ct s 2 &&
     1 ≤ ct s 0 && ct s 0 ≤ 2 && level w a == ct s 0 + 1))

theorem distinct (P : Distinct r) (a : Nat) (e : distinctCheck w a) :
    Holds (valn r w) (pos a) := by
  apply yes
  unfold valn
  simp only [distinctCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at e
  rcases e with ⟨(h|h)|h, hk⟩ | ⟨⟨⟨⟨⟨hs,h1⟩,h2⟩,h3⟩,h4⟩,hk⟩
  · rw [hk,h]; exact P.1
  · rw [hk,h]; exact P.2.1
  · rw [hk,h]; exact P.2.2.1
  · rw [hk]; exact P.2.2.2 _ hs h1 h2 h3 h4

def triplePairs (w a b c d e f : Nat) : Bool :=
  triple w a b c && d < 4096 && e < 4096 && f < 4096 &&
  level w d == 4 && level w e == 4 && level w f == 4 &&
  mask w d == (mask w a ||| mask w b) && mask w e == (mask w a ||| mask w c) &&
  mask w f == (mask w b ||| mask w c)

include L in
theorem rejectPlanes (B : BadPlanes r) (a b c d e f : Nat) (ok : triplePairs w a b c d e f) :
    Holds (valn r w) (neg a ||| neg b ||| neg c ||| neg d ||| neg e ||| neg f) := by
  simp only [triplePairs, triple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,vd⟩,ve⟩,vf⟩,hd⟩,he⟩,hf⟩,md⟩,me⟩,mf⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨va,vb⟩,vc⟩,ha⟩,hb⟩,hc⟩,hp⟩ := ht
  by_cases x : valn r w a
  · by_cases y : valn r w b
    · by_cases z : valn r w c
      · by_cases u : valn r w d
        · by_cases t : valn r w e
          · apply right; apply no r w L f (by simp [valid,vf])
            intro g
            unfold valn at x y z u t g
            rw [ha] at x
            rw [hb] at y
            rw [hc] at z
            rw [hd,md] at u
            rw [he,me] at t
            rw [hf,mf] at g
            exact B _ _ _ hp ⟨x,y,z⟩ ⟨u,t,g⟩
          exact left (right (no r w L e (by simp [valid,ve]) t))
        exact left (left (right (no r w L d (by simp [valid,vd]) u)))
      exact left (left (left (right (no r w L c (by simp [valid,vc]) z))))
    exact left (left (left (left (right (no r w L b (by simp [valid,vb]) y)))))
  exact left (left (left (left (left (no r w L a (by simp [valid,va]) x)))))

def eraseCheck (w a b c d e f : Nat) : Bool :=
  let s := mask w a
  a < 4096 && level w a == 4 && size s == 5 && s < 512 &&
  level w b == 4 && level w c == 4 && level w d == 4 && level w e == 4 && level w f == 4 &&
  (List.range 512).all fun t =>
    !(t &&& s == t && size t == 4) ||
    t == mask w b || t == mask w c || t == mask w d || t == mask w e || t == mask w f

include L in
theorem erase (D : Deletions r) (a b c d e f : Nat) (ok : eraseCheck w a b c d e f) :
    Holds (valn r w) (neg a ||| pos b ||| pos c ||| pos d ||| pos e ||| pos f) := by
  simp only [eraseCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨va,ha⟩,sz⟩,lt⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hall⟩ := ok
  by_cases x : valn r w a
  · unfold valn at x
    rw [ha] at x
    obtain ⟨t,ht,hs,hz,hr⟩ := D _ lt sz x
    have hh := hall t (List.mem_range.mpr ht)
    simp only [hs,hz,beq_self_eq_true,Bool.and_self,Bool.not_true,Bool.false_or,
      Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with (((h|h)|h)|h)|h
    · apply left; apply left; apply left; apply left; apply right; apply yes
      unfold valn; rwa [hb,←h]
    · apply left; apply left; apply left; apply right; apply yes
      unfold valn; rwa [hc,←h]
    · apply left; apply left; apply right; apply yes
      unfold valn; rwa [hd,←h]
    · apply left; apply right; apply yes
      unfold valn; rwa [he,←h]
    · apply right; apply yes
      unfold valn; rwa [hf,←h]
  exact left (left (left (left (left (no r w L a (by simp [valid,va]) x)))))

end Rota.Nine
