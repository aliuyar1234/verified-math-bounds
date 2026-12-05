import AcyclicIndex.Universal

namespace AcyclicIndex.Codegree
open scoped Classical
variable {V C : Type*} [Fintype V] [DecidableEq V]

/-- Every edge carries exactly one color from its own list. At a vertex each
color appears at most once; every subgraph on any two colors is a forest. -/
theorem finite_graph_coloring (G : SimpleGraph V) (L : Sym2 V → Finset C)
    (delta : 2 ≤ G.maxDegree) {b : ℝ} (hb : 1 < b)
    (lists : ∀ e ∈ G.edgeFinset,
      2*(G.maxDegree-1 : Nat) + b*(G.maxDegree-1 : Nat) +
      (capped G : ℝ)/(b*(b^2-1)) ≤ ((L e).card : ℝ)) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f :=
  acyclic_list_coloring G L delta hb lists

theorem four_delta (G : SimpleGraph V) (L : Sym2 V → Finset C) (delta : 2 ≤ G.maxDegree)
    (lists : ∀ e ∈ G.edgeFinset, 4*(G.maxDegree-1) ≤ (L e).card) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f := by
  apply acyclic_list_coloring G L delta Real.one_lt_goldenRatio
  intro e he
  apply le_trans (golden_bound (by exact_mod_cast (min_le_left (G.maxDegree-1) (maxCommon G))))
  exact_mod_cast lists e he

theorem one_fifth (G : SimpleGraph V) (L : Sym2 V → Finset C) (delta : 2 ≤ G.maxDegree)
    (hm : 5*capped G ≤ G.maxDegree-1)
    (lists : ∀ e ∈ G.edgeFinset, ⌈(1481/420:ℝ)*(G.maxDegree-1 : Nat)⌉₊ ≤ (L e).card) :
    ∃ f : Painting V C, Listed L f ∧ Supports G.edgeFinset f ∧ Proper f ∧ Acyclic f := by
  apply acyclic_list_coloring G L delta (b := 4/3) (by norm_num)
  intro e he
  apply (restricted_bound _).trans ((Nat.ceil_le).mp (lists e he))
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
  rw [mul_comm]
  exact_mod_cast hm

theorem one_fifth_rounding (d : Nat) (hd : 0 < d) :
    (⌈(1481/420:ℝ)*d⌉₊ : ℝ) < (3527/1000:ℝ)*d+1 := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ (1481/420:ℝ)*d by positivity)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  linarith

end AcyclicIndex.Codegree
