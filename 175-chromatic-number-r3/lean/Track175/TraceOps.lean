module

public import Track175.TraceGram

@[expose] public section

noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words
set_option maxHeartbeats 550000

def Sym (G : Form) := ∀ i j, G i j = G j i

def FGram (A : Set Torus) (w : Sample → ℝ) (X : Family) : Form :=
  fun i j => E A (w * (X i * X j))

theorem gram_sym (A : Set Torus) (w : Sample → ℝ) (X : Family) : Sym (FGram A w X) := by
  intro i j
  rw [FGram,FGram,mul_comm (X i)]

theorem gram_trace {A : Set Torus} {w : Sample → ℝ} {X : Family}
    (hw : Good w) (hX : ∀ i, Field (X i)) {n : ℕ} {M : Rows} (h : squareRows n M) (hp : PSD M) :
    0 ≤ trace n M (FGram A w X) := trace_nonneg ⟨hw,hX,fun _ _ => rfl⟩ h hp

theorem trace_congr {n : ℕ} {M N : Rows} {G H : Form}
    (h : ∀ i j, i < n → j < n → (rowAt M i j:ℝ)*G i j = (rowAt N i j:ℝ)*H i j) :
    trace n M G = trace n N H := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  exact fun j hj => h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

theorem trace_border (n : ℕ) (M : Rows) {G : Form} (hs : Sym G) :
    trace (n+1) M G = trace n M G +
      (∑ i ∈ Finset.range n, 2*(rowAt M i n:ℝ)*G i n) + (rowAt M n n:ℝ)*G n n := by
  have he (i : ℕ) : (rowAt M n i:ℝ)*G n i = (rowAt M i n:ℝ)*G i n := by
    rw [rowAt_symm,hs n i]
  simp only [trace,Finset.sum_range_succ,Finset.sum_add_distrib,he]
  simp_rw [mul_assoc (2:ℝ),← Finset.mul_sum]
  ring

theorem trace_sub (n : ℕ) (M : Rows) (G H : Form) :
    trace n M (fun i j => G i j - H i j) = trace n M G - trace n M H := by
  simp only [trace,mul_sub,Finset.sum_sub_distrib]

theorem trace_limit {α : Type} {L : Filter α} {G : α → Form} {H : Form} (n : ℕ) (M : Rows)
    (h : ∀ i j, i < n → j < n → Filter.Tendsto (fun u => G u i j) L (nhds (H i j))) :
    Filter.Tendsto (fun u => trace n M (G u)) L (nhds (trace n M H)) := by
  unfold trace
  refine tendsto_finsetSum _ (fun i hi => tendsto_finsetSum _ fun j hj => ?_)
  exact (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).const_mul _

end Track175.ScalarBook
