import RingLoading.Walk
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Finite sums record the cuts of a signed path. Minimizing over the finite set of Boolean signings removes an arbitrarily small error. -/

namespace RingLoading

def Legal (u v x y : ℝ) : Prop := y-x = -u ∨ y-x = v

def PathBound (m : ℕ) (u v : Seq) (B : ℝ) : Prop :=
  ∃ p : Seq, (∀ i < m, Legal (u i) (v i) (p i) (p (i+1))) ∧
    ∀ k ≤ m, |2*p k-p 0-p m| ≤ B

noncomputable def cutSum {m : ℕ} (z : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, if i.val < k then z i else 0

def FinBound {m : ℕ} (u v : Fin m → ℝ) (B : ℝ) : Prop :=
  ∃ z : Fin m → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
    ∀ k : Fin (m+1), |2*cutSum z k.val-cutSum z m| ≤ B

theorem cutSum_succ {m} (z : Fin m → ℝ) (i : ℕ) (hi : i < m) :
    cutSum z (i+1) = cutSum z i + z ⟨i,hi⟩ := by
  classical
  unfold cutSum
  have single : (∑ j : Fin m, if j = ⟨i,hi⟩ then z j else 0) = z ⟨i,hi⟩ := by simp
  rw [← single, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases e : j = ⟨i,hi⟩
  · subst j; simp
  · have ne : j.val ≠ i := fun H => e (Fin.ext H)
    by_cases h : j.val < i <;> simp [e,h,show (j.val < i+1) ↔ j.val < i by omega]

theorem path_to_fin {m u v B} (cert : PathBound m u v B) :
    FinBound (fun i : Fin m => u i.val) (fun i => v i.val) B := by
  obtain ⟨p,hp,H⟩ := cert
  let z (i : Fin m) := p (i.val+1)-p i.val
  have ps : ∀ k ≤ m, cutSum z k = p k-p 0 := by
    intro k
    induction k with
    | zero => simp [cutSum]
    | succ i ih =>
      intro hi
      rw [cutSum_succ _ _ (by omega),ih (by omega)]; dsimp [z]; ring
  refine ⟨z,fun i => hp _ i.isLt,fun k => ?_⟩
  rw [ps _ (by omega),ps _ le_rfl]
  convert H k.val (by omega) using 2; ring

noncomputable def extend {m : ℕ} (u : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : i < m then u ⟨i,hi⟩ else 0

@[simp] theorem extend_fin {m} (u : Fin m → ℝ) (i : Fin m) : extend u i.val = u i := by
  simp [extend,i.isLt]

theorem fin_closed {m : ℕ} {u v : Fin m → ℝ} {B : ℝ}
    (app : ∀ ε > 0, FinBound u v (B+ε)) : FinBound u v B := by
  classical
  let z (c : Fin m → Bool) (i : Fin m) := move (u i) (v i) (c i)
  let score (c : Fin m → Bool) (k : Fin (m+1)) :=
    |2*cutSum (z c) k.val - cutSum (z c) m|
  let peak (c : Fin m → Bool) := Finset.univ.sup' Finset.univ_nonempty (score c)
  obtain ⟨c,_,best⟩ := Finset.exists_min_image Finset.univ peak Finset.univ_nonempty
  have lim : peak c ≤ B := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨w,hw,bd⟩ := app ε he
    let d (i : Fin m) := decide (w i = v i)
    have ez : z d = w := by
      funext i
      rcases hw i with H | H
      · simp [z,d,move,H]; exact Eq.symm
      · simp [z,d,move,H]
    apply (best d (Finset.mem_univ _)).trans
    apply Finset.sup'_le
    intro k _
    simpa [score,ez] using bd k
  refine ⟨z c,fun i => ?_,fun k => (Finset.le_sup' (s := Finset.univ) (score c) (by simp : k ∈ Finset.univ)).trans lim⟩
  cases H : c i <;> simp [z,move,H]

end RingLoading
