module

public import Track175.Trace
public import Track175.FieldMean

@[expose] public section

/-! Pairing a certified nonnegative quadratic form with a Gram matrix
of bounded real random variables. -/
noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words
set_option maxHeartbeats 550000

abbrev Family := ℕ → Sample → ℝ
def vec (X : Family) (u : Sample) : Vector := fun i => X i u

structure Model (A : Set Torus) (w : Sample → ℝ) (X : Family) (G : Form) : Prop where
  good : Good w
  field : ∀ i, Field (X i)
  exp : ∀ i j, E A (w * (X i * X j)) = G i j

def Eval (A : Set Torus) (w : Sample → ℝ) (X : Family) (h : Vector → ℝ) (t : ℝ) : Prop :=
  Field (fun u => w u * h (vec X u)) ∧ E A (fun u => w u * h (vec X u)) = t

variable {A : Set Torus} {w : Sample → ℝ} {X : Family} {G : Form}

namespace Eval
variable {h k : Vector → ℝ} {a b : ℝ}

theorem nonneg (he : Eval A w X h a) (hw : Good w) (hp : ∀ x, 0 ≤ h x) : 0 ≤ a := by
  rw [← he.2]
  exact E_nonneg fun u => mul_nonneg (hw.2 u).1 (hp _)

theorem term (hm : Model A w X G) (c : ℝ) (i j : ℕ) :
    Eval A w X (fun x => c * (x i*x j)) (c * G i j) := by
  have hh : Field (w * (X i * X j)) := hm.good.field.mul ((hm.field _).mul (hm.field _))
  have he : (fun u => w u * (c * (vec X u i * vec X u j))) =
      fun u => c * (w * (X i * X j)) u := by
    funext u
    simp only [vec,Pi.mul_apply,mul_left_comm]
  unfold Eval
  rw [he,E_scale A c (w * (X i * X j)),hm.exp]
  exact ⟨(Field.const _).mul hh,rfl⟩

theorem zero : Eval A w X (fun _ => 0) 0 := by
  simp only [Eval,mul_zero]
  exact ⟨Field.const _,by simp [E]⟩

theorem add (hh : Eval A w X h a) (hk : Eval A w X k b) :
    Eval A w X (fun x => h x + k x) (a+b) := by
  have he : (fun u => w u * (h (vec X u) + k (vec X u))) =
      (fun u => w u * h (vec X u)) + (fun u => w u * k (vec X u)) := by
    funext u; exact mul_add _ _ _
  rw [Eval,he,E_add A hh.1 hk.1,hh.2,hk.2]
  exact ⟨hh.1.add hk.1,rfl⟩

theorem sum {ι : Type} {v : ι → Vector → ℝ} {c : ι → ℝ} (s : Finset ι)
    (h : ∀ i, Eval A w X (v i) (c i)) :
    Eval A w X (fun x => ∑ i ∈ s, v i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem list {ι : Type} {v : ι → Vector → ℝ} {c : ι → ℝ} (s : List ι)
    (h : ∀ i, Eval A w X (v i) (c i)) :
    Eval A w X (fun x => (s.map (fun i => v i x)).sum) (s.map c).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil]; exact zero
  | cons i s ih => simp only [List.map_cons,List.sum_cons]; exact (h i).add ih

theorem matrix (hm : Model A w X G) {n : ℕ} {M : Rows} (h : squareRows n M) :
    Eval A w X (quad M) (trace n M G) := by
  have he : quad M = fun x => trace n M (rankOne x) :=
    funext fun x => (trace_rank h x).symm
  rw [he]
  exact sum _ (v := fun i x => ∑ j ∈ Finset.range n, (rowAt M i j:ℝ)*(x i*x j))
    (fun i => sum _ (v := fun j x => (rowAt M i j:ℝ)*(x i*x j))
      (fun j => term hm _ _ _))

end Eval

theorem trace_nonneg (hm : Model A w X G) {n : ℕ} {M : Rows} (h : squareRows n M)
    (hp : PSD M) : 0 ≤ trace n M G :=
  (Eval.matrix hm h).nonneg hm.good hp

theorem residual_trace (hm : Model A w X G) (l : ℕ) :
    0 ≤ trace 18 (constantPart l) G +
      (entries.map (fun c => 2 * c.exact l * G c.i c.j)).sum := by
  have ht (c : Entry) : Eval A w X (fun x => exactTerm l x c) (2 * c.exact l * G c.i c.j) := by
    simp only [exactTerm,mul_assoc (2*c.exact l)]
    exact Eval.term hm _ _ _
  have he := Eval.list (v := fun c x => exactTerm l x c) entries ht
  exact ((Eval.matrix hm (constant_shape l)).add he).nonneg hm.good (residual_psd l)

end Track175.ScalarBook
