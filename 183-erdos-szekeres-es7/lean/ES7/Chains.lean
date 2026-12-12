import ES7.Plane

/-! Ordered chains and the four-position sign rule. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} (F : Frame S)

def turn (c : Bool) (x y z : ℝ) : Prop :=
  0 < side c * det (F.pt x) (F.pt y) (F.pt z)

def chain (c : Bool) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → F.turn c x y z

def Between (T : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ T ∧ b ∈ T ∧ ∀ x ∈ T, a ≤ x ∧ x ≤ b

def Has (c : Bool) (T : Finset ℝ) (n : ℕ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U

def Ends (c : Bool) (T : Finset ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U ∧ x ∈ U ∧ ∀ y ∈ U, y ≤ x

def Starts (c : Bool) (T : Finset ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U ∧ x ∈ U ∧ ∀ y ∈ U, x ≤ y

variable {F} {c : Bool} {T U : Finset ℝ} {a b d e : ℝ}

theorem chain.subset (h : F.chain c T) (sub : U ⊆ T) : F.chain c U :=
  fun i hi j hj k hk => h i (sub hi) j (sub hj) k (sub hk)

theorem Has.mono {n : ℕ} (h : F.Has c T n) (sub : T ⊆ U) : F.Has c U n := by
  obtain ⟨W,hw,hn,hc⟩ := h
  exact ⟨W,Subset.trans hw sub,hn,hc⟩

theorem Has.shrink {m n : ℕ} (h : F.Has c T n) (le : m ≤ n) : F.Has c T m := by
  obtain ⟨W,hw,hn,hc⟩ := h
  obtain ⟨V,hv,hcard⟩ := exists_subset_card_eq (le.trans_eq hn.symm)
  exact ⟨V,Subset.trans hv hw,hcard,hc.subset hv⟩

theorem turn.flip (h : F.turn c a b d) : ¬ F.turn (!c) a b d := by
  unfold turn at *
  rw [side_flip, neg_mul]
  exact not_lt.mpr (neg_nonpos.mpr h.le)

theorem turn_cases (gp : GeneralPosition S) (c : Bool)
    (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (ab : a < b) (bd : b < d) :
    F.turn c a b d ∨ F.turn (!c) a b d := by
  have hn := gp _ (F.mem _ ha) _ (F.mem _ hb) _ (F.mem _ hd)
    (fun h => ab.ne (F.inj ha hb h)) (fun h => (ab.trans bd).ne (F.inj ha hd h))
    (fun h => bd.ne (F.inj hb hd h))
  unfold turn
  rw [side_flip, neg_mul, neg_pos]
  exact (mul_ne_zero (side_ne c) hn).symm.lt_or_gt

private theorem identity (p x y z o : Point) :
    det p x y * det p z o + det p y z * det p x o = det p x z * det p y o := by
  unfold det
  ring

private theorem sum_sign {u v w r s t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hr : r < 0) (hs : s < 0) (ht : t < 0)
    (he : u*r + v*s = w*t) : 0 < w :=
  pos_of_mul_neg_left (he ▸ add_neg (mul_neg_of_pos_of_neg hu hr)
    (mul_neg_of_pos_of_neg hv hs)) ht.le

/-- If the outer two turns agree, so do both inner ones. -/
theorem join (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b d) (h₂ : F.turn c b d e) :
    F.turn c a b e ∧ F.turn c a d e := by
  have hab := F.left _ ha _ hb ab
  have hbd := F.left _ hb _ hd bd
  have hbe := F.left _ hb _ he (bd.trans de)
  have had := F.left _ ha _ hd (ab.trans bd)
  have hae := F.left _ ha _ he (ab.trans (bd.trans de))
  unfold turn at *
  have step : 0 < side c * det (F.pt a) (F.pt b) (F.pt e) := by
    refine sum_sign h₁ h₂ hbe hab hbd ?_
    have h := identity (F.pt b) (F.pt a) (F.pt d) (F.pt e) F.o
    simp only [det] at h ⊢
    linear_combination -side c * h
  refine ⟨step, ?_⟩
  have hde := F.left _ hd _ he de
  refine sum_sign step h₂ hde hae hbe ?_
  have h := identity (F.pt e) (F.pt a) (F.pt b) (F.pt d) F.o
  simp only [det] at h ⊢
  linear_combination -side c * h

theorem skip_right (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b d) (h₂ : F.turn c a d e) : F.turn c a b e := by
  unfold turn at *
  refine sum_sign h₁ h₂ (F.left _ ha _ he (ab.trans (bd.trans de)))
    (F.left _ ha _ hb ab) (F.left _ ha _ hd (ab.trans bd)) ?_
  have h := identity (F.pt a) (F.pt b) (F.pt d) (F.pt e) F.o
  simp only [det] at h ⊢
  linear_combination side c * h

theorem skip_left (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b e) (h₂ : F.turn c b d e) : F.turn c a d e := by
  unfold turn at *
  refine sum_sign h₁ h₂ (F.left _ hd _ he de)
    (F.left _ ha _ he (ab.trans (bd.trans de))) (F.left _ hb _ he (bd.trans de)) ?_
  have h := identity (F.pt e) (F.pt a) (F.pt b) (F.pt d) F.o
  simp only [det] at h ⊢
  linear_combination -side c * h

theorem chain.append (ht : F.chain c T) (sub : T ⊆ F.Q)
    (ha : a ∈ T) (hb : b ∈ T) (he : e ∈ F.Q) (ab : a < b) (be : b < e)
    (last : ∀ i ∈ T, i ≠ b → i ≤ a) (h : F.turn c a b e) :
    F.chain c (insert e T) := by
  have mx : ∀ i ∈ T, i ≤ b := by
    intro i hi
    by_cases h' : i = b
    · exact h'.le
    exact (last i hi h').trans ab.le
  have edge : ∀ i ∈ T, i < b → F.turn c i b e := by
    intro i hi ib
    rcases (last i hi ib.ne).eq_or_lt with rfl | ia
    · exact h
    exact (join (sub hi) (sub ha) (sub hb) he ia ab be (ht _ hi _ ha _ hb ia ab) h).2
  intro i hi j hj k hk ij jk
  have ke : k ≤ e := (mem_insert.mp hk).elim (·.le) (fun h' => (mx k h').trans be.le)
  have ii := (mem_insert.mp hi).resolve_left ((ij.trans (jk.trans_le ke)).ne)
  have jj := (mem_insert.mp hj).resolve_left (jk.trans_le ke).ne
  rcases mem_insert.mp hk with rfl | kk
  · rcases (mx j jj).eq_or_lt with rfl | jb
    · exact edge i ii ij
    exact (join (sub ii) (sub jj) (sub hb) he ij jb be (ht _ ii _ jj _ hb ij jb) (edge j jj jb)).1
  exact ht _ ii _ jj _ kk ij jk

theorem chain.prepend (ht : F.chain c T) (sub : T ⊆ F.Q)
    (ha : a ∈ F.Q) (hb : b ∈ T) (hd : d ∈ T) (ab : a < b) (bd : b < d)
    (first : ∀ i ∈ T, i ≠ b → d ≤ i) (h : F.turn c a b d) :
    F.chain c (insert a T) := by
  have mn : ∀ i ∈ T, b ≤ i := by
    intro i hi
    by_cases h' : i = b
    · exact h'.ge
    exact bd.le.trans (first i hi h')
  have edge : ∀ i ∈ T, b < i → F.turn c a b i := by
    intro i hi bi
    rcases (first i hi bi.ne').eq_or_lt with rfl | di
    · exact h
    exact (join ha (sub hb) (sub hd) (sub hi) ab bd di h (ht _ hb _ hd _ hi bd di)).1
  intro i hi j hj k hk ij jk
  have ai : a ≤ i := (mem_insert.mp hi).elim (·.ge) (fun h' => ab.le.trans (mn i h'))
  have jj := (mem_insert.mp hj).resolve_left (ai.trans_lt ij).ne'
  have kk := (mem_insert.mp hk).resolve_left (ai.trans_lt (ij.trans jk)).ne'
  rcases mem_insert.mp hi with rfl | ii
  · rcases (mn j jj).eq_or_lt with rfl | bj
    · exact edge k kk jk
    exact (join ha (sub hb) (sub jj) (sub kk) ab bj jk (edge j jj bj) (ht _ hb _ jj _ kk bj jk)).2
  exact ht _ ii _ jj _ kk ij jk

end ES7.Frame
