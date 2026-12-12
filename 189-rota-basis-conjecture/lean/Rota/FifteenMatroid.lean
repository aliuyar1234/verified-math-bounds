import Rota.Fifteen
import Rota.Sparse

/-! Interpretation of the common local rules on a board. -/
namespace Rota.Fifteen
open Set Matroid Initial Reduction Function

abbrev Pos := Fin 5 × Fin 3
def addr (x : Pos) := x.1.val + 5*x.2.val
def pts (s : Nat) : Set Pos := {x | s.testBit (addr x)}
def strip (i : Color) : Set Pos := range (Prod.mk i)

theorem addr_lt (x : Pos) : addr x < 15 := by unfold addr; omega

theorem addr_inj : Injective addr := by
  intro a b e
  unfold addr at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem allbits {x : Nat} (h : x < 15) : ∃ a : Pos, addr a = x :=
  ⟨(⟨x%5,by omega⟩,⟨x/5,by omega⟩),by dsimp [addr]; omega⟩

theorem union_pts (s t) : pts (s ||| t) = pts s ∪ pts t := by
  ext; simp [pts,Nat.testBit_or]

theorem single (x : Pos) : pts (bit (addr x)) = {x} := by
  ext y
  simp [pts,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,addr_inj.eq_iff,eq_comm]

theorem mono_pts {s t} (e : sub s t) : pts s ⊆ pts t := by
  have eq : pts s ∩ pts t = pts s := by
    rw [← show pts (s &&& t) = pts s ∩ pts t by ext; simp [pts,Nat.testBit_and]]
    rw [beq_iff_eq.mp e]
  exact inter_eq_left.mp eq

theorem code_iff (l : List Nat) (i : Nat) : (code l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [code]
  | cons a l ih =>
    change (bit a ||| code l).testBit i = true ↔ _
    simp only [Nat.testBit_or,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := a)]

theorem subset_code {X : Set Pos} {s : Nat} (h : X ⊆ pts s) :
    ∃ t ∈ subsets s X.ncard, pts t = X := by
  classical
  let l := (List.range 15).filter s.testBit
  let u := l.filter fun n => decide (n ∈ addr '' X)
  have he : (↑u.toFinset : Set Nat) = addr '' X := by
    ext n
    simp only [u,l,Finset.mem_coe,List.mem_toFinset,List.mem_filter,List.mem_range,
      decide_eq_true_eq,and_iff_right_iff_imp]
    rintro ⟨x,hx,rfl⟩
    exact ⟨addr_lt x,h hx⟩
  have nodup : u.Nodup := List.nodup_range.filter _ |>.filter _
  have len : u.length = X.ncard := by
    rw [← List.toFinset_card_of_nodup nodup,← ncard_coe_finset,he,ncard_image_of_injective _ addr_inj]
  refine ⟨code u,List.mem_map.mpr ⟨u,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,rfl⟩,?_⟩
  ext a
  change (code u).testBit (addr a) = true ↔ _
  rw [code_iff,← List.mem_toFinset,← Finset.mem_coe,he,addr_inj.mem_set_image]

theorem strip_count (s : Nat) (i : Color) : (pts s ∩ strip i).ncard = rowCt s i.val := by
  let S := Finset.univ.filter fun k : Fin 3 => s.testBit (addr (i,k))
  have eq : pts s ∩ strip i = Prod.mk i '' (S : Set (Fin 3)) := by
    ext ⟨j,k⟩
    simp [pts,strip,S]; grind
  have inj : Injective (Prod.mk i : Fin 3 → Pos) := fun _ _ e => congrArg Prod.snd e
  rw [eq,ncard_image_of_injective _ inj,ncard_coe_finset]
  unfold S
  rw [Finset.card_filter]
  have val (n : Nat) : (if s.testBit n then 1 else 0 : Nat) = (s >>> n) % 2 := by
    rw [show s.testBit n = (s >>> n).testBit 0 by rw [Nat.testBit_shiftRight,Nat.add_zero],
      Nat.testBit_zero]
    simp only [decide_eq_true_eq]; split <;> omega
  simp [Fin.sum_univ_succ,addr,rowCt,Nat.add_comm,Nat.add_assoc,val]

variable {M : Board} {f : Pos → Point}

def interpretation (M : Board) (f : Pos → Point) (s : Nat) := M.Indep (f '' pts s)

theorem augmentation (fi : Injective f) (s x y z : Nat) (hx : x < 15) (hy : y < 15)
    (ne : x ≠ y) (dis : s &&& (bit x ||| bit y) = 0)
    (a : interpretation M f (s ||| bit x ||| bit y)) (b : interpretation M f (s ||| bit z)) :
    interpretation M f (s ||| bit z ||| bit x) ∨ interpretation M f (s ||| bit z ||| bit y) := by
  obtain ⟨u,rfl⟩ := allbits hx
  obtain ⟨v,rfl⟩ := allbits hy
  have uv : u ≠ v := fun e => ne (congrArg addr e)
  have hd : pts s ∩ (pts (bit (addr u)) ∪ pts (bit (addr v))) = ∅ := by
    rw [← union_pts,← show pts (s &&& (bit (addr u) ||| bit (addr v))) =
      pts s ∩ pts (bit (addr u) ||| bit (addr v)) by ext; simp [pts,Nat.testBit_and],dis]
    ext; simp [pts]
  rw [single,single] at hd
  have hu : u ∉ pts s := fun h => (show u ∈ (∅ : Set Pos) from hd ▸ ⟨h,Or.inl rfl⟩).elim
  have hv : v ∉ pts s ∪ {u} := by
    rintro (h|h)
    · exact (show v ∈ (∅ : Set Pos) from hd ▸ ⟨h,Or.inr rfl⟩).elim
    exact uv (mem_singleton_iff.mp h).symm
  have hz : (pts (bit z)).ncard ≤ 1 := ncard_le_one_iff_subsingleton.mpr (by
    intro x hx y hy
    simp [pts,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at hx hy
    exact addr_inj (hx.symm.trans hy))
  simp only [interpretation,union_pts,single] at a b ⊢
  have sz : (f '' (pts s ∪ pts (bit z))).encard < (f '' (pts s ∪ {u} ∪ {v})).encard := by
    rw [fi.encard_image,fi.encard_image,← (Set.toFinite _).cast_ncard_eq,
      ← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt,ncard_union_eq (disjoint_singleton_right.mpr hv),
      ncard_union_eq (disjoint_singleton_right.mpr hu),ncard_singleton,ncard_singleton]
    have := ncard_union_le (pts s) (pts (bit z)); omega
  obtain ⟨e,⟨he,hne⟩,hi⟩ := b.exists_insert_of_encard_lt a sz
  rw [image_union,image_union,image_singleton,image_singleton] at he
  rw [image_union] at hne
  rcases he with (he|he)|he
  · exact (hne (.inl he)).elim
  · left; rw [image_union,image_singleton,union_singleton,← mem_singleton_iff.mp he]; exact hi
  right; rw [image_union,image_singleton,union_singleton,← mem_singleton_iff.mp he]; exact hi

end Rota.Fifteen

namespace Rota.Fifteen
open Set Matroid Initial Reduction Function

variable {M : Board} {f : Pos → Point}

theorem strip_mask (i : Color) : pts (1057 <<< i.val) = strip i := by
  ext ⟨j,k⟩
  have check : ∀ a b : Fin 5, ∀ c : Fin 3,
      (1057 <<< a.val : Nat).testBit (addr (b,c)) = true ↔ a = b := by decide
  simp only [pts, mem_ofPred_eq,check]; simp [strip]

theorem local_laws (h : Input M) (hs : Sparse M) (fi : Injective f)
    {p : Equiv.Perm Color} (fr : ∀ i j, (f (i,j)).1 = p i)
    (ib : interpretation M f 992) (iy : interpretation M f 30) (iy' : interpretation M f 29) :
    Laws (interpretation M f) := by
  have subrow (i) : f '' strip i ⊆ row (p i) := by
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact mem_row_iff.mpr (fr i j)
  have mono {s t} (e : sub s t) (ht : interpretation M f t) : interpretation M f s :=
    Matroid.Indep.subset ht (image_mono (mono_pts e))
  have stripInd (i : Color) : interpretation M f (1057 <<< i.val) := by
    rw [interpretation,strip_mask]; exact (h.2 _).subset (subrow i)
  refine ⟨?_,fun _ _ => mono,augmentation fi,?_⟩
  · intro s e
    simp only [marked,oneRow,Bool.or_eq_true] at e
    rcases e with (((((((e|e)|e)|e)|e)|e)|e)|e)
    · exact mono e (stripInd 0)
    · exact mono e (stripInd 1)
    · exact mono e (stripInd 2)
    · exact mono e (stripInd 3)
    · exact mono e (stripInd 4)
    · exact mono e ib
    · exact mono e iy
    exact mono e iy'
  intro s t x y z hd
  simp only [dense,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨xy,yz⟩,hz⟩,ht⟩,ht'⟩,cx⟩,cy⟩,cz⟩ := hd
  let i : Color := ⟨x,by omega⟩
  let j : Color := ⟨y,by omega⟩
  let k : Color := ⟨z,hz⟩
  let H := f '' pts s
  have hit (u : Color) (c : rowCt s u.val = t) : t ≤ (row (p u) ∩ H).ncard := by
    have le : f '' (pts s ∩ strip u) ⊆ row (p u) ∩ H := subset_inter
      ((image_mono inter_subset_right).trans (subrow u)) (image_mono inter_subset_left)
    have m := ncard_le_ncard le
    rw [ncard_image_of_injective _ fi,strip_count,c] at m
    exact m
  have ge : t+1 ≤ rk M H := by
    by_contra! less
    have low := (hit i cx).trans (ind_le ((h.2 _).subset inter_subset_left) inter_subset_right)
    exact hs.not_three h (p.injective.ne (show i ≠ j from ne_of_lt (show i < j from xy)))
      (p.injective.ne (show i ≠ k from ne_of_lt (show i < k from Nat.lt_trans xy yz))) (p.injective.ne (show j ≠ k from ne_of_lt (show j < k from yz)))
      (ht.trans low) (by omega) ((Nat.le_of_lt_succ less).trans (hit i cx))
      ((Nat.le_of_lt_succ less).trans (hit j cy)) ((Nat.le_of_lt_succ less).trans (hit k cz))
  rw [← Nat.cast_le (α := ℕ∞),cast_rk] at ge
  have ge' : ((t+1 : Nat) : ℕ∞) ≤ (M.comap f).eRk (pts s) := by rw [eRk_comap]; exact ge
  obtain ⟨X,hX,ind,card⟩ := Matroid.le_eRk_iff.mp ge'
  rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_inj] at card
  obtain ⟨u,hu,eq⟩ := subset_code hX
  rw [card] at hu
  exact ⟨u,hu,by rw [interpretation,eq]; exact (comap_indep_iff.mp ind).1⟩

end Rota.Fifteen
