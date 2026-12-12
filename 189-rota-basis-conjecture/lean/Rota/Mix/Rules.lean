import Rota.Mix.Model

/-! Interpretation of all non-comparison variables. Constants may occur where
a designated independent pair fixes the truth of a rank test. -/
namespace Rota.Residual.Mix
open Resolution Fifteen

def kind (a : Nat) := (a >>> 10) % 4
def slotId (a : Nat) := a >>> 12
def subsetId (a : Nat) := a % 1024

variable {w : Nat} (m : Model w) (key : Nat) (g : Test)

def fact (k j s : Nat) : Prop :=
  if k = 0 then m.base.Indep (pts s)
  else if k = 3 then Reached m.Q m.l j s
  else k ≤ rank (m.slot j) s

def valuation (i : Nat) : Prop :=
  let a := atom key i
  if a = 0 then g i else fact m (kind a) (slotId a) (subsetId a)

def enough (w k j s : Nat) (t : Side) : Bool :=
  k ≤ size (s &&& designated w t (ix j))

def trueCase (w k j s : Nat) : Bool :=
  if k = 0 then sub s 31 || sub s 992
  else if k = 3 then j == 0 && s == 0
  else enough w k j s 0 || enough w k j s 1

def falseCase (k j s : Nat) : Bool :=
  if k = 3 then j == 5 else size s < k

def matchesVar (key i k j s : Nat) : Bool :=
  let a := atom key i
  a != 0 && kind a == k && slotId a == j && subsetId a == s

def ante (w key c i k j s : Nat) : Bool :=
  if i = 1 then trueCase w k j s else c.testBit (2*i+1) && matchesVar key i k j s

def consq (key c i k j s : Nat) : Bool :=
  if i = 0 then falseCase k j s else c.testBit (2*i) && matchesVar key i k j s

theorem okVar {i k j s : Nat} (h : matchesVar key i k j s) :
    valuation m key g i = fact m k j s := by
  simp only [matchesVar,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  simp only [valuation,ite_eq_right h.1.1.1,h.1.1.2,h.1.2,h.2]

theorem enough_rank {k j s : Nat} {t : Side} (h : enough w k j s t) :
    k ≤ rank (m.slot j) s := by
  let d := designated w t (ix j)
  have ss : pts (s &&& d) = pts s ∩ pts d := by ext; simp [pts,Nat.testBit_and]
  have hi := (ind_iff _ _).mp ((m.marked j t).subset (show pts (s &&& d) ⊆ pts d by
    rw [ss]; exact Set.inter_subset_right))
  have sub' : sub (s &&& d) s := by
    apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro n
    simp only [Nat.testBit_and]; cases s.testBit n <;> simp
  exact ((show k ≤ size (s &&& d) from of_decide_eq_true h).trans hi).trans (monotone _ sub')

theorem known {k j s : Nat} (h : trueCase w k j s) : fact m k j s := by
  unfold trueCase at h
  unfold fact
  split_ifs at h ⊢
  · exact m.pure _ h
  · obtain ⟨rfl,rfl⟩ : j = 0 ∧ s = 0 := by simpa using h
    exact start _ _
  rcases (Bool.or_eq_true _ _).mp h with a|a <;> exact enough_rank m a

theorem impossible_case {k j s : Nat} (h : falseCase k j s) : ¬ fact m k j s := by
  by_cases e : k = 3
  · simp only [falseCase,e,ite_true,beq_iff_eq] at h
    subst j; subst k
    exact fun r => m.bad (finish r)
  have lt : size s < k := by simpa only [falseCase,e,ite_false,decide_eq_true_eq] using h
  have ne : k ≠ 0 := by omega
  have le : rank (m.slot j) s ≤ size s := by
    rw [← Nat.cast_le (α := ℕ∞),cast_rank,← size_pts,(Set.toFinite _).cast_ncard_eq]
    exact Matroid.eRk_le_encard _ _
  simp only [fact,e,ne,ite_false]
  omega

variable {c i k j s : Nat}

theorem negative (hn : ¬ Holds (valuation m key g) c) (h : ante w key c i k j s) :
    fact m k j s := by
  unfold ante at h
  split at h
  · exact known m h
  obtain ⟨mem,ok⟩ := andB h
  rw [← okVar m key g ok]
  by_contra fail
  apply hn
  refine ⟨2*i+1,mem,?_⟩
  rw [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one,
    show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  exact fail

theorem positive (hn : ¬ Holds (valuation m key g) c) (h : consq key c i k j s) :
    ¬ fact m k j s := by
  unfold consq at h
  split at h
  · exact impossible_case m h
  obtain ⟨mem,ok⟩ := andB h
  rw [← okVar m key g ok]
  intro yes
  apply hn
  refine ⟨2*i,mem,?_⟩
  simpa [Nat.testBit_zero,Nat.shiftRight_eq_div_pow,Nat.pow_one] using yes

end Rota.Residual.Mix

namespace Rota.Residual.Mix
open Resolution Fifteen Matroid Set

variable {w : Nat} (m : Model w) (key : Nat) (g : Test) (c : Nat)
def level (k : Nat) : Bool := k == 1 || k == 2

theorem at_level {k j s : Nat} (h : level k) : fact m k j s ↔ k ≤ rank (m.slot j) s := by
  simp only [level,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> rfl

theorem down (a b j s t : Nat) (h : ante w key c a 2 j s && consq key c b 1 j t &&
    sub t s && size s == 2 && size t == 1) : Holds (valuation m key g) c := by
  by_contra hn
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,sub'⟩,hs⟩,ht⟩ := h
  have le : 2 ≤ rank (m.slot j) s := negative m key g hn ha
  have ind := (ind_iff _ _).mpr (hs.le.trans le)
  exact positive m key g hn hb (ht.ge.trans ((ind_iff _ _).mp (ind.subset (mono_pts sub'))))

theorem grow (a b j s t k : Nat) (h : level k && ante w key c a k j t && consq key c b k j s &&
    sub t s) : Holds (valuation m key g) c := by
  by_contra hn
  obtain ⟨u,sub'⟩ := andB h
  obtain ⟨v,hb⟩ := andB u
  obtain ⟨hk,ha⟩ := andB v
  exact positive m key g hn hb ((at_level m hk).mpr
    (((at_level m hk).mp (negative m key g hn ha)).trans (monotone _ sub')))

theorem rise (a b d e j s t k : Nat)
    (h : level k && ante w key c a 0 0 t && consq key c b k j t &&
      ante w key c d k j s && consq key c e 0 0 s && sub t s && decide (size s ≤ size t + 1)) :
    Holds (valuation m key g) c := by
  by_contra hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,hd⟩,he⟩,sub'⟩,sz⟩ := h
  exact positive m key g hn he (m.rise sub' sz (negative m key g hn ha)
    (mt (at_level m hk).mpr (positive m key g hn hb)) ((at_level m hk).mp (negative m key g hn hd)))

theorem augment (a b d e j x y z : Nat)
    (h : x < 10 && y < 10 && z < 10 && x != y && x != z && y != z &&
      ante w key c a 2 j (bit x ||| bit y) && ante w key c b 1 j (bit z) &&
      consq key c d 2 j (bit x ||| bit z) && consq key c e 2 j (bit y ||| bit z)) :
    Holds (valuation m key g) c := by
  by_contra hn
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,xy⟩,xz⟩,yz⟩,ha⟩,hb⟩,hd⟩,he⟩ := h
  obtain ⟨u,rfl⟩ := allbits hx
  obtain ⟨v,rfl⟩ := allbits hy
  obtain ⟨r,rfl⟩ := allbits hz
  have uv : u ≠ v := fun eq => xy (congrArg addr eq)
  have ur : u ≠ r := fun eq => xz (congrArg addr eq)
  have vr : v ≠ r := fun eq => yz (congrArg addr eq)
  have two (i k : Ten) (ne : i ≠ k) : fact m 2 j (bit (addr i) ||| bit (addr k)) ↔
      (m.slot j).Indep {i,k} := by
    have eq : pts (bit (addr i) ||| bit (addr k)) = {i,k} := by
      rw [union_pts,single,single,union_singleton,pair_comm]
    have sz : size (bit (addr i) ||| bit (addr k)) = 2 := by rw [← size_pts,eq,ncard_pair ne]
    rw [← eq,ind_iff,sz]; rfl
  have one : (m.slot j).Indep {r} := by
    rw [← single r,ind_iff,← size_pts,single,ncard_singleton]
    exact negative m key g hn hb
  obtain ⟨a,ma,ind⟩ := one.exists_insert_of_encard_lt ((two u v uv).mp (negative m key g hn ha))
    (by rw [encard_pair uv,encard_singleton]; decide)
  rcases (show a = u ∨ a = v from ma.1) with rfl|rfl
  · exact positive m key g hn hd ((two _ _ ur).mpr ind)
  exact positive m key g hn he ((two _ _ vr).mpr ind)

theorem advanceState (a b d j s x y : Nat)
    (h : j < 5 && x < 5 && y < 5 && (s &&& mixed (ix x) (ix y)) == 0 &&
      ante w key c a 3 j s && ante w key c b 2 j (mixed (ix x) (ix y)) &&
      consq key c d 3 (j+1) (s ||| mixed (ix x) (ix y))) : Holds (valuation m key g) c := by
  by_contra hn
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hj,_⟩,_⟩,fresh⟩,ha⟩,hb⟩,hd⟩ := h
  let i : Slot := ⟨j,hj⟩
  exact positive m key g hn hd (advance i _ _ (negative m key g hn ha) fresh
    ((m.pair_flag i _ _).mp (negative m key g hn hb)))

end Rota.Residual.Mix

namespace Rota.Residual.Mix
open Resolution Fifteen

variable {w : Nat} (m : Model w) (key : Nat) (g : Test) (c : Nat)

theorem expand (a j s k u : Nat)
    (h : level k && ante w key c a k j s &&
      ((masks s k).zipIdx.all fun p => consq key c (lookup u p.2) k j p.1)) :
    Holds (valuation m key g) c := by
  by_contra hn
  obtain ⟨low,all⟩ := andB h
  obtain ⟨hk,ha⟩ := andB low
  obtain ⟨v,hv,le⟩ := threshold _ ((at_level m hk).mp (negative m key g hn ha))
  obtain ⟨t,ht⟩ := List.mem_iff_get.mp hv
  have mem : (v,t.val) ∈ (masks s k).zipIdx := by
    rw [← ht]
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp)
  have no := positive m key g hn (List.all_eq_true.mp all _ mem)
  exact no ((at_level m hk).mpr le)

def quota (u j : Nat) := (u >>> (j*15)) % 4
def boundOK (key c s u j : Nat) : Bool :=
  let n := quota u j
  n == 2 || (level (n+1) && consq key c ((u >>> (j*15+2)) % 8192) (n+1) j s)
def maximum (u : Nat) := quota u 0 + (quota u 1 + (quota u 2 + (quota u 3 + quota u 4)))

theorem capacity (a s u : Nat)
    (h : ante w key c a 0 0 s && decide (maximum u < 2 * size s) &&
      ((List.finRange 5).all fun j => boundOK key c s u j.val)) :
    Holds (valuation m key g) c := by
  by_contra hn
  obtain ⟨left,all⟩ := andB h
  obtain ⟨ha,lt⟩ := andB left
  have ub (i : Slot) : rank (m.slot i.val) s ≤ quota u i.val := by
    have test := List.all_eq_true.mp all i (List.mem_finRange _)
    simp only [boundOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at test
    rcases test with full|⟨level',hit⟩
    · exact (m.bound _ _).trans full.ge
    exact Nat.le_of_lt_succ (lt_of_not_ge (mt (at_level m level').mpr (positive m key g hn hit)))
  have tot : (∑ j : Slot, quota u j.val) = maximum u := by
    simp only [Slot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    rfl
  have lo := (m.capacity (s := s) (negative m key g hn ha)).trans
    (Finset.sum_le_sum (fun j _ => ub j))
  rw [tot] at lo
  exact not_lt_of_ge lo (of_decide_eq_true lt)

end Rota.Residual.Mix

namespace Rota.Residual.Mix
open Resolution Fifteen Matroid Set

variable {w : Nat} (m : Model w) (key : Nat) (g : Test)

def transferred (v u : Nat) (t : Side) (j : Slot) : Nat :=
  bit (location (move u t j) (flipRow u t)) ||| bit (location (move u t (read v t j)) (flipRow u t))

def feasible (w key c v u data : Nat) : Bool :=
  (List.finRange 2).all fun t => (List.finRange 5).all fun j =>
    let s := transferred v u t j
    size s == 2 && ante w key c (lookup data (location j t)) 2 (slotMap u j).val s

theorem transfer (c v u data : Nat)
    (test : (representatives.contains v && decide (cost v < cost w) && invertible u) &&
      feasible w key c v u data) : Holds (valuation m key g) c := by
  by_contra hn
  obtain ⟨cheaper,all⟩ := andB test
  apply m.opt.improve v u cheaper
  intro t j
  obtain ⟨sz,hit⟩ := andB (List.all_eq_true.mp (List.all_eq_true.mp all t
    (List.mem_finRange _)) j (List.mem_finRange _))
  have ok : 2 ≤ rank (m.slot (slotMap u j).val) (transferred v u t j) := negative m key g hn hit
  have ind := (ind_iff _ _).mpr ((beq_iff_eq.mp sz).le.trans ok)
  have eq (a : Slot) : pts (bit (location a (flipRow u t))) = {(a,flipRow u t)} :=
    single (a,flipRow u t)
  rw [transferred,union_pts,eq,eq,union_singleton,pair_comm,Model.slot,Model.ix_val] at ind
  have act := (comap_indep_iff.mp ind).1
  rwa [image_insert_eq,image_singleton] at act

end Rota.Residual.Mix
