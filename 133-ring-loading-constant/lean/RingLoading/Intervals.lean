import RingLoading.Instance
import Mathlib.Data.Fintype.Sort

/-! For pairwise crossing intervals ordered by their left endpoints, the intervals containing an edge form a prefix or a suffix. -/

namespace RingLoading

def inside (l r e : ℕ) : Prop := l ≤ e ∧ e < r

instance (l r e : ℕ) : Decidable (inside l r e) := inferInstanceAs (Decidable (_ ∧ _))

def contribution (l r e : ℕ) (d f : ℝ) : ℝ := if inside l r e then f else d-f

def Cross (l r L R : ℕ) : Prop :=
  (l < L ∧ L < r ∧ r < R) ∨ (L < l ∧ l < R ∧ R < r)

private theorem prefix_cut {m : ℕ} (p : Fin m → Prop)
    (down : ∀ i j, i ≤ j → p j → p i) :
    ∃ k : Fin (m+1), ∀ i, p i ↔ i.val < k.val := by
  classical
  by_cases ex : ∃ n, ∃ i : Fin m, i.val = n ∧ ¬ p i
  · obtain ⟨j,hj,bad⟩ := Nat.find_spec ex
    refine ⟨⟨Nat.find ex,by omega⟩,fun i => ⟨?_,?_⟩⟩
    · intro h
      change i.val < Nat.find ex
      by_contra! h'
      exact bad (down j i (by change j.val ≤ i.val; omega) h)
    · intro h
      by_contra no
      exact (Nat.find_min ex h) ⟨i,rfl,no⟩
  · refine ⟨Fin.last m,fun i => ⟨fun _ => i.isLt,fun _ => ?_⟩⟩
    by_contra no
    exact ex ⟨i.val,i,rfl,no⟩

private theorem prefix_sum {m} (z : Fin m → ℝ) (k : Fin (m+1)) :
    (∑ i, if i.val < k.val then z i else -z i) = 2*cutSum z k.val-cutSum z m := by
  unfold cutSum
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k.val <;> simp [h,i.isLt]; ring

theorem crossing_changes {m} (l r : Fin m → ℕ) (L : Monotone l) (R : Monotone r)
    (overlap : ∀ i j, l i < r j) (d f : Fin m → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (feas : ∀ i, 0 ≤ f i ∧ f i ≤ d i) (cap : ∀ i, d i ≤ D) :
    ∃ c : Fin m → Bool, ∀ e : ℕ,
      (∑ i, (contribution (l i) (r i) e (d i) (if c i then d i else 0) -
        contribution (l i) (r i) e (d i) (f i))) ≤ (5/4)*D := by
  classical
  obtain ⟨z,hz,H⟩ := scaled_instance D (1/4) hD (by norm_num) le_rfl
    f (fun i => d i-f i) (fun i => (feas i).1) (fun i => sub_nonneg.mpr (feas i).2)
    (fun i => by simpa using cap i) (by
      intro i j _; left
      rcases le_total (d i) (D/2) with p|p
      · left; linarith
      · right; linarith)
  let c i := decide (z i = d i-f i)
  have change (i) (e) : contribution (l i) (r i) e (d i) (if c i then d i else 0) -
      contribution (l i) (r i) e (d i) (f i) = if inside (l i) (r i) e then z i else -z i := by
    rcases hz i with h|h <;> simp only [c,contribution,decide_eq_true_eq] <;>
      split_ifs <;> linarith
  refine ⟨c,fun e => ?_⟩
  simp only [change]
  by_cases late : ∀ i, l i ≤ e
  · obtain ⟨k,hk⟩ := prefix_cut (fun i => r i ≤ e) (fun i j lij h => (R lij).trans h)
    have S : (∑ i, if inside (l i) (r i) e then z i else -z i) =
        -(∑ i, if i.val < k.val then z i else -z i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : r i ≤ e <;> simp [inside,late i,h,show i.val < k.val ↔ r i ≤ e from (hk i).symm]
    rw [S,prefix_sum]
    have bound := (abs_le.mp (H k)).1
    linarith
  · push Not at late
    obtain ⟨j,hj⟩ := late
    obtain ⟨k,hk⟩ := prefix_cut (fun i => l i ≤ e) (fun i j lij h => (L lij).trans h)
    have S (i) : inside (l i) (r i) e ↔ i.val < k.val := by
      have := overlap j i
      simpa [inside,show e < r i by omega] using hk i
    simp only [S,prefix_sum]
    have bound := (abs_le.mp (H k)).2
    linarith

end RingLoading
