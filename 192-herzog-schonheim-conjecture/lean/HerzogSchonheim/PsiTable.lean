module

public import HerzogSchonheim.ThetaTable
public import HerzogSchonheim.DensityShift
import Mathlib.Tactic.Linarith

/-! # Exact inclusion and exclusion after shifting both five and seven -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Psi
open Finset
open scoped Classical
variable {n a b : ℕ}

noncomputable def inter (a b : ℕ) :=
  a.lcm b / 2^(moved true (a.lcm b) - max (moved true a) (moved true b))

def JoinOK (a b j : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < j ∧ j ∣ a.lcm b ∧
  moved true j = max (moved true a) (moved true b) ∧
  a.lcm b = 2^(moved true (a.lcm b) - max (moved true a) (moved true b)) * j

noncomputable instance (a b j : ℕ) : Decidable (JoinOK a b j) := by
  unfold JoinOK
  infer_instance

private theorem join_level {j : ℕ} (h : JoinOK a b j) (t : Axis) (ht : t ∈ psi n) :
    t.level j = max (t.level a) (t.level b) := by
  obtain ⟨ha,hb,hj,_,he,hl⟩ := h
  have hh (p : ℕ) (hp : p ≠ 2) :
      j.factorization p = max (a.factorization p) (b.factorization p) := by
    have hu := congrArg (fun x : ℕ => x.factorization p) hl
    simp only [Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hj.ne',
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_two.factorization,
      Finsupp.single_apply,Ne.symm hp,ite_false,smul_zero,zero_add] at hu
    exact hu.symm
  simp only [psi,List.mem_cons] at ht
  rcases ht with rfl | rfl | rfl | ht
  · exact he
  · exact hh 5 (by decide)
  · exact hh 7 (by decide)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact hh p (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hp)))).1

private theorem join_pass {c : Box} {j : ℕ}
    (h : ∀ t ∈ c, t.level j = max (t.level a) (t.level b)) (x : Point) :
    Pass c j x ↔ Pass c a x ∧ Pass c b x := by
  induction c generalizing x with
  | nil => simp [Pass]
  | cons t c ih =>
    cases x with
    | nil => simp [Pass]
    | cons k x =>
      simp only [Pass,h t List.mem_cons_self,max_le_iff,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),and_comm,and_left_comm,and_assoc]

noncomputable def checkList : List ℕ → ℕ → Bool
  | [], _ => true
  | b::l, a => decide (JoinOK a b (inter a b)) && checkList l a && checkList l (inter a b)

noncomputable def valueList : List ℕ → ℕ → ℚ
  | [], _ => 0
  | b::l, a => (inter a b:ℚ)⁻¹ + valueList l a - valueList l (inter a b)

private theorem list_exact (hc : Scheme (psi n) n) (ha0 : a ∣ n)
    (l : List ℕ) (hd : ∀ b ∈ l, b ∣ n) (h : checkList l a = true) :
    avg (psi n) (fun x => flag (Pass (psi n) a x ∧ ∃ i ∈ l, Pass (psi n) i x)) =
      valueList l a := by
  induction l generalizing a with
  | nil => simp [avg_const,flag,valueList]
  | cons b l ih =>
    simp only [checkList,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hj,ha⟩,hi⟩ := h
    obtain ⟨hb0,hd'⟩ := List.forall_mem_cons.mp hd
    have hj0 := hj.2.2.2.1.trans (Nat.lcm_dvd ha0 hb0)
    have hv := hc.2 _ hj0
    let c := psi n
    let j := inter a b
    have hh (x : Point) :
        flag (Pass c a x ∧ ∃ i ∈ b::l, Pass c i x) +
        flag (Pass c j x ∧ ∃ i ∈ l, Pass c i x) =
        flag (Pass c j x) + flag (Pass c a x ∧ ∃ i ∈ l, Pass c i x) := by
      have ht : Pass c j x ↔ Pass c a x ∧ Pass c b x := join_pass (join_level hj) x
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,ht]
      by_cases h1 : Pass c a x <;> by_cases h2 : Pass c b x <;>
        by_cases h3 : ∃ i ∈ l, Pass c i x <;> simp [h1,h2,h3,flag]
    have he := congrArg (avg c) (funext hh)
    unfold c j at he
    rw [avg_add,avg_add,ih ha0 hd' ha,ih hj0 hd' hi,prob_pass hv.1,hv.2] at he
    rw [valueList,eq_sub_iff_add_eq]
    exact he

theorem psi_table (hc : Scheme (psi n) n)
    (l : List ℕ) (hd : ∀ b ∈ l, b ∣ n) (h : checkList l 1 = true) :
    density (psi n) l.toFinset id = valueList l 1 := by
  rw [← list_exact hc (one_dvd _) l hd h]
  apply congrArg (avg _)
  funext x
  simp only [List.mem_toFinset,id_eq]
  apply congrArg flag
  apply propext
  refine (and_iff_right_of_imp ?_).symm
  rintro ⟨i,hi,hx⟩
  have hu : ∀ j ∈ l, 0 < j := by
    clear hi hx hd
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [checkList,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.forall_mem_cons.mpr ⟨h.1.1.2.1,ih h.1.2⟩
  exact pass_dvd (by decide) (hu _ hi) (one_dvd _) _ hx

end HerzogSchonheim.Exponents.Psi
