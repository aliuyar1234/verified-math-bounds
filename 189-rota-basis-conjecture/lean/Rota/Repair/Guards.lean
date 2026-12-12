import Rota.Repair.Rules

/-! Guards used when improving a circuit of size three or four. -/
namespace Rota.Fifteen.Repair
open Resolution Nine

def allGood (I : Test) (l : List Nat) := ∀ s ∈ l, I s
def allBad (I : Test) (l : List Nat) := ∀ s ∈ l, ¬ I s

def NoGain (d : Nat) (I : Test) := ∀ a b y, pack3 a b y → I a → I b →
  (d = 3 → ∃ t ∈ subsets y 4, I t) → ¬ allGood I (subsets y d)

def indices (s : Nat) := (List.range 15).filter s.testBit

def guard (y b c z x _i : Nat) :=
  [b,c] ++ (indices z).map (fun j => y ^^^ bit j) ++
  (indices b).map (fun j => (z ^^^ bit x) ||| bit j)

def escapes (y b z x i : Nat) :=
  z :: ((indices b).filter (fun j => j % 5 != i)).map (fun j => (y ^^^ bit x) ||| bit j)

def trigger (d y b c z x i : Nat) : Bool :=
  pack3 b c y && (subsets y d).contains z && x < 15 && z.testBit x && i < 5 && rowCt z i == 0

def NoExposure (d : Nat) (I : Test) := ∀ y b c z x i, trigger d y b c z x i →
  allGood I (guard y b c z x i) → ¬ allBad I (escapes y b z x i)

def isSet (c i : Nat) : Bool := c &&& bit i == bit i

def present (d w c m : Nat) (l : List Nat) : Bool :=
  l.zipIdx.all fun a =>
    let k := lookup m a.2
    if k == 0 then fixed d a.1
    else atom w k != 0 && atom w k == a.1 && isSet c (2*k+1)

def absent (w c m : Nat) (l : List Nat) : Bool :=
  l.zipIdx.all fun a =>
    let k := lookup m a.2
    atom w k != 0 && atom w k == a.1 && isSet c (2*k)

variable {I : Test} {d w c : Nat} {g : Test} {l : List Nat} {m : Nat}

theorem mem_position {s : Nat} (h : s ∈ l) : ∃ k, (s,k) ∈ l.zipIdx := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  exact ⟨i.val,List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [← hi]; simp)⟩

theorem forced {v : Test} {i : Nat} (no : ¬ Holds v c) (h : isSet c i) : ¬ literal v i := by
  have m := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp h)
  simp [Nat.testBit_and,bit,Nat.one_shiftLeft] at m
  exact fun hi => no ⟨i,m,hi⟩

theorem getAll (L : Frame d I) (no : ¬ Holds (value I w g) c) (h : present d w c m l) :
    allGood I l := by
  intro s hs
  obtain ⟨i,hi⟩ := mem_position hs
  have e := List.all_eq_true.mp h _ hi
  let k := lookup m i
  change (if k == 0 then fixed d s else atom w k != 0 && atom w k == s && isSet c (2*k+1)) = true at e
  split at e
  · simp only [fixed,Bool.or_eq_true,List.any_eq_true,List.mem_range] at e
    rcases e with (h|h)|⟨j,hj,h⟩
    · exact L.common.known s h
    · exact L.common.mono _ _ h L.donor
    exact L.common.mono _ _ h (L.deletions _ hj)
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  have t := forced no e.2
  rw [literal,Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at t
  have nz : s ≠ 0 := e.1.2 ▸ e.1.1
  simpa [value,e.1.2,nz] using t

theorem getNone (no : ¬ Holds (value I w g) c) (h : absent w c m l) : allBad I l := by
  intro s hs
  obtain ⟨i,hi⟩ := mem_position hs
  have e := List.all_eq_true.mp h _ hi
  let k := lookup m i
  change (atom w k != 0 && atom w k == s && isSet c (2*k)) = true at e
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e
  have t := forced no e.2
  have nz : s ≠ 0 := e.1.2 ▸ e.1.1
  simpa [literal,value,Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,e.1.2,nz] using t

variable (I : Test) (d w : Nat) (g : Test) (L : Frame d I)

include L in
theorem noIso (h : NoExposure d I) (c y b u z x i m n : Nat)
    (e : (trigger d y b u z x i && present d w c m (guard y b u z x i) &&
      absent w c n (escapes y b z x i)) = true) : Holds (value I w g) c := by
  simp only [Bool.and_eq_true] at e
  by_contra hn
  exact h _ _ _ _ _ _ e.1.1 (getAll L hn e.1.2) (getNone hn e.2)

end Rota.Fifteen.Repair

namespace Rota.Fifteen.Repair
open Resolution Nine

def all5 (v : Test) (a b c d e : Nat) : Prop := v a ∨ v b ∨ v c ∨ v d ∨ v e

def check5 (w u : Nat) (k : Nat) : Bool :=
  atom w k != 0 && (subsets u 4).contains (atom w k)

def gain (w d c m a b y : Nat) : Bool :=
  pack3 a b y && present d w c m ([a,b] ++ subsets y d)

variable (I : Test) (d w : Nat) (g : Test) (L : Frame d I)

include L in
theorem noGain (h : NoGain d I) (c m a b y s : Nat)
    (e : (gain w d c m a b y && (d != 3 || ((subsets y 4).contains s && fixed d s))) = true) :
    Holds (value I w g) c := by
  simp only [gain,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,List.contains_iff_mem] at e
  by_contra hn
  have hall := getAll L hn e.1.2
  apply h _ _ _ e.1.1 (hall a (by simp)) (hall b (by simp)) _ (fun u hu => hall u (by simp [hu]))
  intro hd
  obtain ⟨mem,ok⟩ := e.2.resolve_left (not_not.mpr hd)
  refine ⟨s,mem,?_⟩
  simp only [fixed,Bool.or_eq_true,List.any_eq_true,List.mem_range] at ok
  rcases ok with (m|m)|⟨j,hj,m⟩
  · exact L.common.known s m
  · exact L.common.mono _ _ m L.donor
  exact L.common.mono _ _ m (L.deletions _ hj)

include L in
theorem noGain5 (h : NoGain d I) (c m a b y n i j k l r : Nat)
    (e : (gain w d c m a b y && isSet c (2*n+1) && check5 w y i && check5 w y j &&
      check5 w y k && check5 w y l && check5 w y r) = true)
    (eq : value I w g n = all5 (value I w g) i j k l r) :
    Holds (value I w g) c := by
  simp only [gain,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,mv⟩,hit⟩,hi⟩,hj⟩,hk⟩,hl⟩,hr⟩ := e
  by_contra hn
  have hall := getAll L hn mv
  apply h _ _ _ hp (hall a (by simp)) (hall b (by simp)) _ (fun u hu => hall u (by simp [hu]))
  intro _
  have t := forced hn hit
  rw [literal,Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega,eq] at t
  have val : all5 (value I w g) i j k l r := by simpa using t
  have found (v : Nat) (ok : check5 w y v) (yes : value I w g v) :
      ∃ s ∈ subsets y 4, I s := by
    simp only [check5,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at ok
    exact ⟨_,ok.2,by simpa [value,ok.1] using yes⟩
  rcases val with m|m|m|m|m
  · exact found i hi m
  · exact found j hj m
  · exact found k hk m
  · exact found l hl m
  exact found r hr m

theorem gate5In (v : Test) (n i j k l r x : Nat) (m : [i,j,k,l,r].contains x)
    (eq : v n = all5 v i j k l r) : Holds v (bit (2*x+1) ||| pos n) := by
  by_cases a : v x
  · apply right; apply yes
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at m
    rw [eq,all5]; grind
  apply left
  refine ⟨2*x+1,by simp [bit,Nat.one_shiftLeft],?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*x+1)/2=x by omega,show (2*x+1)%2=1 by omega]
  exact a

theorem gate5Out (v : Test) (n i j k l r : Nat) (eq : v n = all5 v i j k l r) :
    Holds v (bit (2*n+1) ||| (pos i ||| (pos j ||| (pos k ||| (pos l ||| pos r))))) := by
  by_cases a : v n
  · apply right
    rcases eq.mp a with a|a|a|a|a
    · exact left (yes a)
    · exact right (left (yes a))
    · exact right (right (left (yes a)))
    · exact right (right (right (left (yes a))))
    exact right (right (right (right (yes a))))
  apply left
  refine ⟨2*n+1,by simp [bit,Nat.one_shiftLeft],?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
  exact a

end Rota.Fifteen.Repair
