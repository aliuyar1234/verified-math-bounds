module

public import HerzogSchonheim.BoxCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The five axes in a fixed order -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Theta Finset
open scoped Classical

theorem swap (a b : Axis) (l : List ℕ) :
    density [a,b] l.toFinset id = density [b,a] l.toFinset id := by
  let F (x y : Point) := flag (∃ i ∈ l, a.level i ≤ x.headD 0 ∧ b.level i ≤ y.headD 0)
  have he := avg_comm [a] [b] F
  simp only [F,avg,List.headD_cons] at he
  simpa only [density,avg,Pass,List.mem_toFinset,id_eq,and_true,true_and,and_comm] using he

theorem cons_eq {c d : Box} (h : ∀ l : List ℕ, density c l.toFinset id = density d l.toFinset id)
    (a : Axis) (l : List ℕ) :
    density (a::c) l.toFinset id = density (a::d) l.toFinset id := by
  rw [density,density,avg,avg]
  apply congrArg (geometric a.r a.cap)
  funext j
  simpa only [density,Pass,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,id_eq,and_assoc]
    using h (l.filter (fun i => decide (a.level i ≤ j)))

def ratios (p : ℕ) : List ℚ := [1/2,2/5,2/7,1/3,1/(p:ℚ)]

noncomputable def levels (p d : ℕ) : Point :=
  [moved true d,d.factorization 5,d.factorization 7,d.factorization 3,d.factorization p]

noncomputable def amount (p : ℕ) (l : List ℕ) := tally (ratios p) (l.map (levels p))

theorem amount_upper {n p : ℕ} (h : Last n p) (l : List ℕ) :
    density (psi n) l.toFinset id ≤ amount p l := by
  let b := [first n true,five n,seven n,plain n 3,plain n p]
  have he : density (psi n) l.toFinset id = density b l.toFinset id := by
    have hh : (((n.primeFactors.erase 2).erase 5).erase 7) = [3,p].toFinset := by
      ext k
      rw [h.primes]
      have := h.large
      simp
      omega
    rw [psi,ordinary,hh]
    have hn : [3,p].Nodup := by have := h.large;simp;omega
    have ht := List.toFinset_toList hn
    have hv : [3,p].toFinset.toList = [3,p] ∨ [3,p].toFinset.toList = [p,3] :=
      List.perm_pair.mp ht
    rcases hv with ht|ht
    · rw [ht];rfl
    rw [ht]
    exact cons_eq (cons_eq (cons_eq (swap (plain n p) (plain n 3)) (seven n)) (five n))
      (first n true) _
  have hr : b.map Axis.r = ratios p := by
    have h2 : 2 ≤ p := h.prime.two_le
    simp [b,ratios,first,five,seven,axis,plain,max_eq_right h2,one_div]
  rw [he,amount,← hr]
  exact tally_upper b l

end HerzogSchonheim.Exponents.Table

