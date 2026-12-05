import AmbidextrousSofa.BodyGrid
import AmbidextrousSofa.RoundedMatrix
import AmbidextrousSofa.IntegerChecks.Tables

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Slices

def areaBlock (start count : Nat) (c : ℚ) : QTerms :=
  (List.range count).map fun i => (start+i,c)
def areaTerms (n : Nat) (T v : ℚ) : QTerms :=
  (0,2*T*v-1)::(areaBlock 1 n (1/(n:ℚ))++areaBlock (1+n) n (1/(n:ℚ)))

theorem qEval_append (x : Nat → ℝ) (a b : QTerms) : qEval x (a++b)=qEval x a+qEval x b := by
  induction a with
  | nil => simp [qEval]
  | cons h t ih =>
    cases h
    simp [qEval,ih,add_assoc]

private theorem eval_range (x : Nat → ℝ) (s n : Nat) (c : ℚ) :
    qEval x (areaBlock s n c)=(c:ℝ)*(∑ i ∈ Finset.range n, x (s+i)) := by
  induction n with
  | zero => simp [areaBlock,qEval]
  | succ n ih =>
    simp only [areaBlock,List.range_succ,List.map_append,List.map_singleton,qEval_append,Finset.sum_range_succ,qEval,add_zero]
    rw [← areaBlock,ih]
    ring

theorem areaTerms_eval {s z} (b : SliceBody s z) (n : Nat) (hn : 0<n) (T v : ℚ)
    (hT : 0 ≤ T) (large : (T:ℝ)*z^2 ≤ (volume s).toReal) (x : Nat → ℝ) (xz : x 0=z)
    (low : ∀ i<n,x (1+i)=cellAverage (bottom s) n i)
    (high : ∀ i<n,x (1+n+i)=cellAverage (top s z) n i) :
    qEval x (areaTerms n T v) ≤ ((T*v^2 : ℚ):ℝ) := by
  have hh := b.area_rows hn (by exact_mod_cast hT) large (v:ℝ)
  simp only [areaTerms,qEval,qEval_append,eval_range,xz,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow]
  have h₁ : (∑ i ∈ Finset.range n,x (1+i))=∑ i ∈ Finset.range n,cellAverage (bottom s) n i :=
    Finset.sum_congr rfl fun i hi => low i (Finset.mem_range.mp hi)
  have h₂ : (∑ i ∈ Finset.range n,x (1+n+i))=∑ i ∈ Finset.range n,cellAverage (top s z) n i :=
    Finset.sum_congr rfl fun i hi => high i (Finset.mem_range.mp hi)
  rw [h₁,h₂]
  rw [Finset.sum_add_distrib] at hh
  rw [← mul_add,one_div,mul_comm (n:ℝ)⁻¹,← div_eq_mul_inv]
  exact hh

theorem areaTerms_indices {s n : Nat} (h : 2*n<s) (T v : ℚ) : ∀ t ∈ areaTerms n T v, t.1<s := by
  intro t ht
  simp only [areaTerms,List.mem_cons,List.mem_append,areaBlock,List.mem_map,List.mem_range] at ht
  rcases ht with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> dsimp <;> omega

private theorem sameRow {a b : Row}
    (h : (a.code==b.code && a.cap==b.cap && a.rhs==b.rhs)=true) : a=b := by
  obtain ⟨⟨hc,hm⟩,hr⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq] using h
  cases a;cases b;congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- This is the actual first row from the exported shared bank. -/
theorem bank_zero :
    IntegerChecks.rows.get 0=roundedRow 100000 1000000000 true
      (areaTerms 24 (16499/10000) (53/100)) ((16499/10000)*(53/100)^2) := by
  apply sameRow
  decide +kernel

theorem bank_zero_from_body {s z} (b : SliceBody s z) (large : (16499/10000:ℝ)*z^2 ≤ (volume s).toReal)
    {d : Nat} (hd : 48<d) (x : Nat → ℝ) (bound : ∀ i, -2 ≤ x i) (xz : x 0=z)
    (low : ∀ i<24,x (1+i)=cellAverage (bottom s) 24 i)
    (high : ∀ i<24,x (25+i)=cellAverage (top s z) 24 i) :
    (IntegerChecks.rows.get 0).holds (fun i : Fin d => 100000*x i.val) := by
  rw [bank_zero]
  apply roundedRow_holds 100000 1000000000 true _ _ x bound (areaTerms_indices hd _ _)
  apply areaTerms_eval b _ (by decide) _ _ (by norm_num) _ x xz low high
  norm_num at *
  exact large

end AmbidextrousSofa.Radix
