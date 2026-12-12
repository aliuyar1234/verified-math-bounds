module

public import Track175.Occupation

@[expose] public section

/-! The three-point function depends only on the unordered side lengths,
including degenerate triangles. Values at impossible triangles are zero. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Set Triangle
open scoped Classical
set_option maxHeartbeats 1300000

def F (p : ℝ) (A : Set Torus) (d : ℕ) := radial p A (d/1000)

def Represents (p : ℝ) (A : Set Torus) (a b c : ℕ) (x : ℝ) : Prop :=
  ∃ u v : Space, ‖u‖ = (a:ℝ)/1000 ∧ ‖v‖ = (b:ℝ)/1000 ∧
    ‖u-v‖ = (c:ℝ)/1000 ∧ triple p A u v = x

def T (p : ℝ) (A : Set Torus) (k : Key) : ℝ :=
  if h : ∃ x, Represents p A k.1 k.2.1 k.2.2 x then h.choose else 0

variable {A : Set Torus} {p x : ℝ} {a b c : ℕ}

theorem Represents.unique (h : Represents p A a b c x) (hA : MeasurableSet A) :
    T p A (a,b,c) = x := by
  unfold T
  rw [dite_eq_left (show ∃ y, Represents p A a b c y from ⟨x,h⟩)]
  obtain ⟨u,v,hu,hv,hd,hx⟩ := h
  obtain ⟨w,z,hw,hz,he,ht⟩ := (show ∃ y, Represents p A a b c y from
    ⟨x,u,v,hu,hv,hd,hx⟩).choose_spec
  exact ht.symm.trans ((triple_congr hA p (hw.trans hu.symm) (hz.trans hv.symm)
    (he.trans hd.symm)).trans hx)

theorem Represents.ab (h : Represents p A a b c x) : Represents p A b a c x := by
  obtain ⟨u,v,hu,hv,hd,hx⟩ := h
  refine ⟨v,u,hv,hu,(norm_sub_rev v u).trans hd,?_⟩
  rw [← hx,triple,triple,joint,joint,mul_comm (X A p v)]

theorem Represents.bc (h : Represents p A a b c x) (hA : MeasurableSet A) :
    Represents p A a c b x := by
  obtain ⟨u,v,hu,hv,hd,hx⟩ := h
  refine ⟨0-u,v-u,by simpa using hu,(norm_sub_rev v u).trans hd,?_,?_⟩
  · rw [sub_sub_sub_cancel_right,zero_sub,norm_neg,hv]
  · rw [← move_joint hA, ← hx,triple,joint,joint,mul_left_comm]

theorem Represents.sortAB (h : Represents p A a b c x) :
    Represents p A (min a b) (max a b) c x := by
  rcases le_total a b with he|he
  · simpa [he] using h
  · simpa [he] using h.ab

theorem Represents.sortBC (h : Represents p A a b c x) (hA : MeasurableSet A) :
    Represents p A a (min b c) (max b c) x := by
  rcases le_total b c with he|he
  · simpa [he] using h
  · simpa [he] using h.bc hA

theorem Represents.routed_eq (h : Represents p A a b c x) (hA : MeasurableSet A) :
    routed (T p A) a b c = x := by
  have he := (h.sortAB.sortBC hA).sortAB.unique hA
  have hm : min (min a b) (min (max a b) c) = min (min a b) c := by omega
  rw [hm] at he
  exact he

theorem T_nonneg (p : ℝ) (A : Set Torus) (k : Key) : 0 ≤ T p A k := by
  unfold T
  split
  · rename_i h
    obtain ⟨u,v,_,_,_,ht⟩ := h.choose_spec
    rw [← ht]
    exact E_nonneg fun s => mul_nonneg (bounds _ _ _ _).1
      (mul_nonneg (bounds _ _ _ _).1 (bounds _ _ _ _).1)
  · exact le_rfl

theorem F_nonneg (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (d : ℕ) :
    0 ≤ F p A d := by
  have he := pair hA hd p 0 ((d/1000:ℝ) • axis)
  rw [sub_zero,norm_smul,norm_axis,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one] at he
  unfold F
  rw [← he]
  exact E_nonneg fun s => mul_nonneg (bounds _ _ _ _).1 (bounds _ _ _ _).1

theorem Represents.upper (h : Represents p A a b c x) (hA : MeasurableSet A)
    (hd : 0 < density A) : x ≤ F p A a ∧ x ≤ F p A b ∧ x ≤ F p A c := by
  obtain ⟨u,v,hu,hv,hdist,rfl⟩ := h
  have ha := pair hA hd p 0 u
  have hb := pair hA hd p 0 v
  have hc := pair hA hd p u v
  rw [sub_zero,hu] at ha
  rw [sub_zero,hv] at hb
  rw [norm_sub_rev,hdist] at hc
  unfold F triple joint
  rw [← ha,← hb,← hc]
  have h0 := good hA p 0
  have h1 := good hA p u
  have h2 := good hA p v
  have hh := h0.mul (h1.mul h2)
  refine ⟨E_mono hh (h0.mul h1) ?_, E_mono hh (h0.mul h2) ?_, E_mono hh (h1.mul h2) ?_⟩
  · intro s
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h1.2 s).1 (h2.2 s).2) (h0.2 s).1
  · intro s
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h2.2 s).1 (h1.2 s).2) (h0.2 s).1
  · intro s
    exact mul_le_of_le_one_left ((h1.mul h2).2 s).1 (h0.2 s).2

theorem upper (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    upperCondition (F p A) (T p A) := by
  intro a b c
  let k := key a b c
  by_cases h : ∃ x, Represents p A k.1 k.2.1 k.2.2 x
  · have hh := h.choose_spec.upper hA hd
    change T p A k ≤ _ ∧ T p A k ≤ _ ∧ T p A k ≤ _
    rw [T, dite_eq_left h]
    have get (d : ℕ) (he : d = k.1 ∨ d = k.2.1 ∨ d = k.2.2) : h.choose ≤ F p A d := by
      rcases he with rfl | rfl | rfl
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    exact ⟨get a (by unfold k key; simp only; omega), get b (by unfold k key; simp only; omega),
      get c (by unfold k key; simp only; omega)⟩
  · have ht : routed (T p A) a b c = 0 := dite_eq_right h
    rw [ht]
    exact ⟨F_nonneg hA hd p a,F_nonneg hA hd p b,F_nonneg hA hd p c⟩

end Track175.Occupation
