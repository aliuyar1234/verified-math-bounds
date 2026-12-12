module
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
/-! A projective order and supporting lines in the original affine plane. -/
noncomputable section
namespace ES7
open Finset

abbrev Point := ℝ × ℝ

def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def GeneralPosition (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0

def HasHeptagon (S : Finset Point) : Prop :=
  ∃ T ⊆ S, T.card = 7 ∧ ConvexIndependent ℝ (fun x : ↥T => (x : Point))

theorem cyclic (a b c : Point) : det a b c = det b c a := by
  unfold det
  ring

theorem swap (a b c : Point) : det a c b = -det a b c := by
  unfold det
  ring

@[simp] theorem det_left (a b : Point) : det a b a = 0 := by simp [det]
@[simp] theorem det_right (a b : Point) : det a b b = 0 := by simp [det, mul_comm]

def side (c : Bool) : ℝ := if c then 1 else -1
@[simp] theorem side_flip (c : Bool) : side (!c) = -side c := by cases c <;> simp [side]
theorem side_ne (c : Bool) : side c ≠ 0 := by cases c <;> simp [side]

/-- Every vertex has a supporting line through one other vertex. -/
def Supported (T : Finset Point) : Prop :=
  ∀ a ∈ T, ∃ (b : Point) (c : Bool), a ≠ b ∧
    ∀ x ∈ T, x ≠ a → x ≠ b → 0 < side c * det a b x

private theorem supporting_convex (a b : Point) (c : Bool) :
    Convex ℝ {x : Point | 0 < side c * det a b x ∨ x = b} := by
  intro x hx y hy u v hu hv huv
  change 0 < side c * det a b x ∨ x = b at hx
  change 0 < side c * det a b y ∨ y = b at hy
  change 0 < side c * det a b (u • x + v • y) ∨ u • x + v • y = b
  rcases hu.eq_or_lt with hu | hu
  · subst u
    simp only [zero_add] at huv
    simpa [huv] using hy
  rcases hv.eq_or_lt with hv | hv
  · subst v
    simp only [add_zero] at huv
    simpa [huv] using hx
  have he : side c * det a b (u • x + v • y) =
      u * (side c * det a b x) + v * (side c * det a b y) := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination side c * ((b.1-a.1)*a.2 - (b.2-a.2)*a.1) * huv
  rw [he]
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · exact .inl (add_pos (mul_pos hu hx) (mul_pos hv hy))
  · left
    simpa using mul_pos hu hx
  · left
    simpa using mul_pos hv hy
  · right
    rw [← add_smul, huv, one_smul]

theorem Supported.independent {T : Finset Point} (h : Supported T) :
    ConvexIndependent ℝ (fun x : ↥T => (x : Point)) := by
  intro s x hx
  by_contra hn
  obtain ⟨b,c,hne,hb⟩ := h x x.property
  have hsub : (fun y : ↥T => (y : Point)) '' s ⊆
      {z : Point | 0 < side c * det x b z ∨ z = b} := by
    rintro _ ⟨y,hy,rfl⟩
    exact or_iff_not_imp_right.mpr (hb _ y.property (fun e => hn (Subtype.ext e ▸ hy)))
  have hp := convexHull_min hsub (supporting_convex x b c) hx
  exact (lt_irrefl (0 : ℝ)) (by simpa using hp.resolve_right hne)

theorem avoiding {S T : Finset Point} (h : ¬ HasHeptagon S)
    (ht : T ⊆ S) (hs : Supported T) : T.card ≤ 6 := by
  by_contra! hsize
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show 7 ≤ T.card by omega)
  exact h ⟨U, Subset.trans hu ht, hc, hs.independent.mono (show (↑U : Set Point) ⊆ ↑T from hu)⟩

/-- Only the abscissae are transformed. All determinants use original points. -/
structure Frame (S : Finset Point) where
  o : Point
  Q : Finset ℝ
  pt : ℝ → Point
  root : o ∈ S
  mem : ∀ i ∈ Q, pt i ∈ S
  different : ∀ i ∈ Q, pt i ≠ o
  inj : Set.InjOn pt ↑Q
  left : ∀ i ∈ Q, ∀ j ∈ Q, i < j → det o (pt i) (pt j) < 0
  size : Q.card + 1 = S.card

private theorem height_exists (S : Finset Point) :
    ∃ t : ℝ, Set.InjOn (fun a : Point => a.2 + t*a.1) ↑S := by
  let bad := (S ×ˢ S).image fun z => (z.2.2-z.1.2) / (z.1.1-z.2.1)
  let M := (insert 0 bad).max' (insert_nonempty _ _)
  let t := M+1
  have ht : t ∉ bad := by
    intro hm
    have : t ≤ M := le_max' _ t (mem_insert_of_mem hm)
    unfold t at this
    linarith
  refine ⟨t, ?_⟩
  intro a ha b hb he
  change a.2 + t*a.1 = b.2 + t*b.1 at he
  by_cases e : a.1 = b.1
  · exact Prod.ext e (by rw [e] at he; linarith)
  exfalso
  apply ht
  exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,
    (div_eq_iff (sub_ne_zero.mpr e)).mpr (by linarith)⟩

theorem makeFrame {S : Finset Point} (gp : GeneralPosition S) (ne : S.Nonempty) :
    Nonempty (Frame S) := by
  obtain ⟨t,ht⟩ := height_exists S
  let f := fun a : Point => a.2 + t*a.1
  obtain ⟨o,ho,hmin⟩ := S.exists_min_image f ne
  let U := S.erase o
  let d := fun a => f a - f o
  let x := fun a : Point => (a.1-o.1) / d a
  have pos : ∀ a ∈ U, 0 < d a := by
    intro a ha
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    exact sub_pos.mpr ((hmin a ha').lt_of_ne (fun h => hne (ht ha' ho h.symm)))
  have e : ∀ a b, det o a b = (a.1-o.1)*d b - (b.1-o.1)*d a := by
    intros
    unfold det d f
    ring
  have hi : Set.InjOn x ↑U := by
    intro a ha b hb he
    by_contra hne
    obtain ⟨ao,as⟩ := mem_erase.mp ha
    obtain ⟨bo,bs⟩ := mem_erase.mp hb
    apply gp o ho a as b bs ao.symm bo.symm hne
    rw [e, sub_eq_zero]
    exact (div_eq_div_iff (pos _ ha).ne' (pos _ hb).ne').mp he
  let Q := U.image x
  have pre : ∀ i : ℝ, ∃ a : Point, i ∈ Q → a ∈ U ∧ x a = i := by
    intro i
    by_cases h : i ∈ Q
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      exact ⟨a, fun _ => ⟨ha, he⟩⟩
    exact ⟨o,fun hi' => (h hi').elim⟩
  choose p hp using pre
  refine ⟨⟨o,Q,p,ho,fun i h => (mem_erase.mp (hp i h).1).2,
    fun i h => (mem_erase.mp (hp i h).1).1, ?_, ?_, ?_⟩⟩
  · intro i hi' j hj' h
    exact (hp i hi').2.symm.trans ((congrArg x h).trans (hp j hj').2)
  · intro i hi' j hj' h
    rw [e, sub_neg]
    apply (div_lt_div_iff₀ (pos _ (hp i hi').1) (pos _ (hp j hj').1)).mp
    exact (hp i hi').2.trans_lt (h.trans_eq (hp j hj').2.symm)
  · unfold Q
    rw [card_image_of_injOn hi]
    exact card_erase_add_one ho

end ES7
