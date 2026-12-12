import ES7.High
import ES7.Activation

/-! Common data for the variable-order selections. Index zero of the suffix
is the last ordinary point. The first special endpoint has suffix index six. -/
noncomputable section
namespace ES7
open Finset Frame

def lastIdx (j : Bool) : ℕ := if j then 8 else 6
def ordinary (j : Bool) : ℕ := if j then 21 else 23

structure Contact (j : Bool) (h : ℕ) where
  S : Finset Point
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  K : Finset ℝ
  R : Finset ℝ
  W : Finset ℝ
  w : F.Witnesses K R
  sub : W ⊆ R
  size : W.card = ordinary j
  no : ¬ F.Has true W 6
  highSize : (F.high W).card = h
  highRange : ordinary j - 20 ≤ h ∧ h ≤ ordinary j - 12
  q : ℕ → ℝ
  last : q 0 ∈ W
  mx : ∀ i ∈ W, i ≤ q 0
  mono : ∀ i k, i < k → k ≤ lastIdx j + 5 → q i < q k
  kept : ∀ i, (1 ≤ i ∧ i ≤ 5) ∨ (lastIdx j < i ∧ i ≤ lastIdx j + 5) → q i ∈ K
  rejected : ∀ i, 6 ≤ i → i ≤ lastIdx j → q i ∈ R
  cups : ∀ i k l, i < k → k < l → l ≤ lastIdx j + 5 →
    (l ≤ 5 ∨ lastIdx j ≤ i ∨ (6 ≤ i ∧ l ≤ lastIdx j)) → F.turn true (q i) (q k) (q l)
  fall : F.Falls (q 0) (q 6)
  shared : ∃ x ∈ W, ∃ a ∈ W, ∃ b ∈ W, ∃ d ∈ W, ∃ f ∈ W,
    F.Path6 true x a b d f (q 6) ∧ (j = true → F.Path6 true x a b d f (q 7))

namespace Frame
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ} {a b e v z : ℝ} {j : Bool} {h : ℕ}

theorem piece (w : F.Witnesses K R) (hv : v ∈ R) :
    ∃ p : ℕ → ℝ, p 0 = v ∧ (∀ i, 1 ≤ i → i ≤ 5 → p i ∈ K) ∧
      (∀ i k, i < k → k ≤ 5 → p i < p k) ∧
      ∀ i k l, i < k → k < l → l ≤ 5 → F.turn true (p i) (p k) (p l) := by
  obtain ⟨U,hu,t,_,sz,ch,span⟩ := w.retained hv
  obtain ⟨p,hp,pv,_⟩ := Run.make (l := 0) (r := 5) sz (by decide) span
  refine ⟨p,pv,?_,fun i k ik kl => hp.lt i k (by omega) ik kl,?_⟩
  · intro i lo hi
    exact (mem_insert.mp (hu (hp.mem i (by omega) hi))).resolve_left
      ((pv.symm.trans_lt (hp.lt 0 i le_rfl (by omega) hi)).ne')
  intro i k l ik kl hi
  exact hp.turn ch ik kl (by omega) hi

theorem make_contact (w : F.Witnesses K R) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) (sw : W ⊆ R) (sz : W.card = ordinary j)
    (no : ¬ F.Has true W 6) (early : ∀ i ∈ W, i < a)
    (highSize : (F.high W).card = h) (range : ordinary j - 20 ≤ h ∧ h ≤ ordinary j - 12)
    (ar : a ∈ R) (zr : z ∈ R)
    (block : (j = false ∧ a = z) ∨ (j = true ∧ b ∈ R ∧ a < b ∧ b < z ∧ F.turn true a b z))
    (shared : ∃ x ∈ W, ∃ i ∈ W, ∃ k ∈ W, ∃ d ∈ W, ∃ f ∈ W,
      F.Path6 true x i k d f a ∧ (j = true → F.Path6 true x i k d f b)) :
    Nonempty (Contact j h) := by
  obtain ⟨x,hx,i,hi,k,hk,d,hd,f,hf,ca,cb⟩ := shared
  have st : W ⊆ insert a W := subset_insert _ _
  have ea := ca.toEnd (st hx) (st hi) (st hk) (st hd) (st hf) (mem_insert_self _ _)
  have non : W.Nonempty := ⟨x,hx⟩
  obtain ⟨v,hv,mx⟩ := W.exists_max_image id non
  change ∀ i ∈ W, i ≤ v at mx
  have fall := fall_of_end w gp avoid sw no early ea (w.sub ar) hv
    (fun _ hm => mx _ (mem_high.mp hm).1)
  obtain ⟨U,hu,t,tk,us,uc,span⟩ := w.retained (sw hv)
  have ta : t < a := by
    rcases lt_trichotomy t a with h | h | h
    · exact h
    · exact (disjoint_left.mp w.disj tk (h.symm ▸ ar)).elim
    exact ((chord gp avoid (Subset.trans hu (insert_subset (w.sub (sw hv)) w.bal.1))
      us uc span (w.sub ar) (early _ hv) h).flip (fall t (w.bal.1 tk) h)).elim
  obtain ⟨p,hp,pv,pt⟩ := Run.make (l := 0) (r := 5) us (by decide) span
  obtain ⟨u,uz,um,uo,ut⟩ := piece w zr
  let q := fun n => if n ≤ 5 then p n else if n = 6 then a else
    if n = 7 ∧ j = true then b else u (n - lastIdx j)
  have lo : ∀ n, n ≤ 5 → q n = p n := fun _ h => ite_eq_left h
  have zero : q 0 = v := (lo 0 (by decide)).trans pv
  have six : q 6 = a := by simp [q]
  have seven : j = true → q 7 = b := by intro h; simp [q,h]
  have last : ∀ n, lastIdx j ≤ n → q n = u (n - lastIdx j) := by
    intro n hn
    rcases block with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · change 6 ≤ n at hn
      rcases hn.eq_or_lt with rfl | lt
      · simp [q,lastIdx,uz]
      simp [q,show ¬ n ≤ 5 by omega,lt.ne']
    change 8 ≤ n at hn
    simp [q,show ¬ n ≤ 5 by omega,show n ≠ 6 by omega,show n ≠ 7 by omega]
  have qz : q (lastIdx j) = z := by rw [last _ le_rfl,Nat.sub_self,uz]
  have adj : ∀ n, n < lastIdx j+5 → q n < q (n+1) := by
    intro n hn
    by_cases h : n < 5
    · rw [lo _ h.le,lo _ (by omega)]
      exact hp.lt _ _ (by omega) (by omega) (by omega)
    by_cases g : n = 5
    · subst n
      rw [lo _ le_rfl,pt,six]
      exact ta
    by_cases upper : lastIdx j ≤ n
    · rw [last _ upper,last _ (by omega)]
      exact uo _ _ (by omega) (by omega)
    rcases block with ⟨rfl,_⟩ | ⟨rfl,_,ab,bz,_⟩
    · change ¬ 6 ≤ n at upper
      omega
    change ¬ 8 ≤ n at upper
    change q 8 = z at qz
    have q7 := seven rfl
    rcases (show n = 6 ∨ n = 7 by omega) with rfl | rfl
    · exact six.trans_lt (ab.trans_eq q7.symm)
    exact q7.trans_lt (bz.trans_eq qz.symm)
  have mono : ∀ i k, i < k → k ≤ lastIdx j+5 → q i < q k := by
    intro l r lr rr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases (show l ≤ r by omega).eq_or_lt with rfl | lt
      · exact adj _ (by omega)
      exact (ih lt (by omega)).trans (adj _ (by omega))
  refine ⟨⟨S,gp,avoid,F,K,R,W,w,sw,sz,no,highSize,range,q,zero.symm ▸ hv,
    fun i hi => (mx i hi).trans_eq zero.symm,mono,?_,?_,?_,?_,?_⟩⟩
  · rintro n (⟨ln,nn⟩ | ⟨ln,nn⟩)
    · rw [lo n nn]
      exact (mem_insert.mp (hu (hp.mem n (by omega) nn))).resolve_left
        (pv.symm.trans_lt (hp.lt 0 n le_rfl (by omega) nn)).ne'
    rw [last _ ln.le]
    exact um _ (by omega) (by omega)
  · intro n ln nn
    rcases block with ⟨rfl,_⟩ | ⟨rfl,br,_⟩
    · change n ≤ 6 at nn
      rw [ln.antisymm nn |>.symm,six]
      exact ar
    change n ≤ 8 at nn
    change q 8 = z at qz
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl | rfl | rfl
    · exact six.symm ▸ ar
    · exact (seven rfl).symm ▸ br
    exact qz.symm ▸ zr
  · intro i k l ik kl hl ht
    rcases ht with e | e | ⟨e,g⟩
    · rw [lo _ (by omega),lo _ (by omega),lo _ e]
      exact hp.turn uc ik kl (by omega) e
    · rw [last _ e,last _ (by omega),last _ (by omega)]
      exact ut _ _ _ (by omega) (by omega) (by omega)
    rcases block with ⟨rfl,_⟩ | ⟨rfl,_,_,_,abc⟩
    · change l ≤ 6 at g
      omega
    change l ≤ 8 at g
    change q 8 = z at qz
    rw [show i = 6 by omega,show k = 7 by omega,show l = 8 by omega,six,seven rfl,qz]
    exact abc
  · rw [zero,six]
    exact fall
  refine ⟨x,hx,i,hi,k,hk,d,hd,f,hf,by rw [six]; exact ca,?_⟩
  intro h
  rw [seven h]
  exact cb h

end Frame
end ES7
