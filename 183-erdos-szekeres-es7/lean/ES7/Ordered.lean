import ES7.FixedSelection

noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {K R W : Finset ℝ} {a b e v z : ℝ} {m : ℕ}

structure Run (p : ℕ → ℝ) (T : Finset ℝ) (l r : ℕ) : Prop where
  mem : ∀ i, l ≤ i → i ≤ r → p i ∈ T
  lt : ∀ i j, l ≤ i → i < j → j ≤ r → p i < p j

namespace Run
variable {p q : ℕ → ℝ} {T : Finset ℝ} {l r : ℕ}
theorem replace (h : Run p T l r) (eq : ∀ i, l ≤ i → i ≤ r → q i = p i) :
    Run q T l r := by
  constructor
  · intro i li ir
    rw [eq i li ir]
    exact h.mem _ li ir
  intro i j li ij jr
  rw [eq i li (by omega),eq j (by omega) jr]
  exact h.lt _ _ li ij jr

theorem make (sz : T.card = r-l+1) (lr : l ≤ r) (span : Between T a b) :
    ∃ p : ℕ → ℝ, Run p T l r ∧ p l = a ∧ p r = b := by
  let f := T.orderEmbOfFin sz
  let p := fun i : ℕ => if h : i-l < r-l+1 then f ⟨i-l,h⟩ else 0
  have good : Run p T l r := by
    constructor
    · intro i _ ir
      dsimp [p]
      rw [dite_eq_left (by omega)]
      exact orderEmbOfFin_mem T sz _
    intro i j li ij jr
    dsimp [p]
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    apply f.strictMono
    show i-l < j-l
    omega
  have cover : ∀ x ∈ T, ∃ i, l ≤ i ∧ i ≤ r ∧ p i = x := by
    intro x hx
    have rangeEq : Set.range f = ↑T := range_orderEmbOfFin T sz
    obtain ⟨k,hk⟩ := (show x ∈ Set.range f from rangeEq.symm ▸ (show x ∈ (↑T : Set ℝ) from hx))
    refine ⟨k.val+l,by omega,by omega,?_⟩
    dsimp [p]
    rw [dite_eq_left (by omega),← hk]
    exact congrArg f (Fin.ext (by simp))
  refine ⟨p,good,?_,?_⟩
  · obtain ⟨i,li,ir,h⟩ := cover a span.1
    rcases li.eq_or_lt with rfl | lt
    · exact h
    exact ((good.lt _ _ le_rfl lt ir).not_ge (h.symm ▸ (span.2.2 _ (good.mem _ le_rfl lr)).1)).elim
  obtain ⟨i,li,ir,h⟩ := cover b span.2.1
  rcases ir.eq_or_lt with rfl | lt
  · exact h
  exact ((good.lt _ _ li lt le_rfl).not_ge (h.symm ▸ (span.2.2 _ (good.mem _ lr le_rfl)).2)).elim

theorem turn (run : Run p T l r) (ch : F.chain true T)
    {i j k : ℕ} (ij : i < j) (jk : j < k) (li : l ≤ i) (kr : k ≤ r) :
    F.turn true (p i) (p j) (p k) :=
  ch _ (run.mem _ li (by omega)) _ (run.mem _ (by omega) (by omega))
    _ (run.mem _ (by omega) kr) (run.lt _ _ li ij (by omega)) (run.lt _ _ (by omega) jk kr)

end Run

/-- Assemble the five ordered blocks, with overlaps at the first and last
selected high point and at the final rejected point. -/
theorem stitch {A H B M C : Finset ℝ} {x y u t : ℝ}
    (size : m = 14 ∨ m = 16)
    (aSize : A.card = 5) (aspan : Between A x y)
    (hSize : H.card = m-4) (hspan : Between H y v)
    (bSize : B.card = 6) (bspan : Between B v u)
    (mSize : M.card = 17-m) (mspan : Between M a z)
    (cSize : C.card = 6) (cspan : Between C z t) (ua : u < a) :
    ∃ p : ℕ → ℝ, Run p A 0 4 ∧ Run p H 4 (m-1) ∧ Run p B (m-1) (m+4) ∧
      Run p M (m+5) 21 ∧ Run p C 21 26 ∧ p 21 = z ∧
      ∀ i j, i < j → j < 27 → p i < p j := by
  obtain ⟨d,hd,_,dy⟩ := Run.make (l := 0) (r := 4) aSize (by decide) aspan
  obtain ⟨g,hg,gy,gv⟩ := Run.make (l := 4) (r := m-1) (by omega) (by omega) hspan
  obtain ⟨h,hh,hv,hu⟩ := Run.make (l := m-1) (r := m+4) (by omega) (by omega) bspan
  obtain ⟨j,hj,ja,jz⟩ := Run.make (l := m+5) (r := 21) (by omega) (by omega) mspan
  obtain ⟨k,hk,kz,_⟩ := Run.make (l := 21) (r := 26) cSize (by decide) cspan
  let p := fun i => if i ≤ 4 then d i else if i ≤ m-1 then g i else
    if i ≤ m+4 then h i else if i ≤ 21 then j i else k i
  have pa : Run p A 0 4 := hd.replace (by intro i _ hi; simp [p,hi])
  have ph : Run p H 4 (m-1) := by
    apply hg.replace
    intro i lo hi
    rcases lo.eq_or_lt with rfl | lt
    · simp [p,dy,gy]
    simp [p,lt.not_ge,hi]
  have pb : Run p B (m-1) (m+4) := by
    apply hh.replace
    intro i lo hi
    have ni : ¬ i ≤ 4 := by omega
    rcases lo.eq_or_lt with rfl | lt
    · simp [p,ni,gv,hv]
    simp [p,ni,lt.not_ge,hi]
  have pm : Run p M (m+5) 21 := by
    apply hj.replace
    intro i lo hi
    simp [p,show ¬ i ≤ 4 by omega,show ¬ i ≤ m-1 by omega,show ¬ i ≤ m+4 by omega,hi]
  have pz : p 21 = z := by
    simp [p,show ¬ 21 ≤ m-1 by omega,show ¬ 21 ≤ m+4 by omega,jz]
  have pc : Run p C 21 26 := by
    apply hk.replace
    intro i lo hi
    rcases lo.eq_or_lt with rfl | lt
    · exact pz.trans kz.symm
    simp [p,show ¬ i ≤ 4 by omega,show ¬ i ≤ m-1 by omega,show ¬ i ≤ m+4 by omega,lt.not_ge]
  refine ⟨p,pa,ph,pb,pm,pc,pz,?_⟩
  have adj : ∀ i, i < 26 → p i < p (i+1) := by
    intro i hi
    by_cases h1 : i < 4
    · exact pa.lt _ _ (by omega) (by omega) (by omega)
    by_cases h2 : i < m-1
    · exact ph.lt _ _ (by omega) (by omega) (by omega)
    by_cases h3 : i < m+4
    · exact pb.lt _ _ (by omega) (by omega) (by omega)
    by_cases h4 : i = m+4
    · subst i
      exact lt_of_le_of_lt (bspan.2.2 _ (pb.mem _ (by omega) le_rfl)).2
        (ua.trans_le (mspan.2.2 _ (pm.mem _ (by omega) (by omega))).1)
    by_cases h5 : i < 21
    · exact pm.lt _ _ (by omega) (by omega) (by omega)
    exact pc.lt _ _ (by omega) (by omega) (by omega)
  intro i j ij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i ≤ j by omega).eq_or_lt with rfl | lt
    · exact adj _ (by omega)
    exact (ih lt (by omega)).trans (adj _ (by omega))

end ES7.Frame
