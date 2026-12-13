module

public import HerzogSchonheim.WeightedBase
import Mathlib.Tactic.Ring

/-! # A common factor scales a union by its reciprocal -/

public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical
variable {r : ℚ} {m n : ℕ}

private theorem cap_eq (hm : m ≤ n) (F : ℕ → ℚ) (hf : ∀ j, m ≤ j → F j = F m) :
    geometric r m F = geometric r n F := by
  induction m generalizing n F with
  | zero =>
    have hh : F = fun _ => F 0 := funext fun j => hf j (Nat.zero_le j)
    calc
      _ = F 0 := rfl
      _ = geometric r n (fun _ => F 0) := (geo_const r n _).symm
      _ = _ := congrArg (geometric r n) hh.symm
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [geometric,geometric,ih (n := n) (by omega) _ (fun j hj => hf (j+1) (by omega))]

private theorem geo_shift (hm : m ≤ n) (F J : ℕ → ℚ) (h0 : ∀ j, j < m → J j = 0)
    (hj : ∀ j, J (j+m) = F j) :
    geometric r n J = r^m * geometric r (n-m) F := by
  induction m generalizing n J with
  | zero => simp [funext (show ∀ j, J j = F j from hj)]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [geometric,h0 0 (by omega),ih (n := n) (by omega) _
        (fun j h => h0 (j+1) (by omega)) (fun j => hj j),Nat.succ_sub_succ_eq_sub,pow_succ]
      ring

theorem density_shift (c : Box) {ι : Type*} (S : Finset ι) (d : ι → ℕ) {b : ℕ}
    (hb : 0 < b) (hd : ∀ i ∈ S, 0 < d i ∧ Fits c (d i * b)) (hf : Fits c b) :
    density c S (fun i => d i * b) = wt c b * density c S d := by
  induction c generalizing S with
  | nil => simp [density,wt,avg,Pass]
  | cons a c ih =>
    let T (j : ℕ) := S.filter fun i => a.level (d i) ≤ j
    let V (j : ℕ) := S.filter fun i => a.level (d i * b) ≤ j
    let F (j : ℕ) := density c (T j) d
    let J (j : ℕ) := density c (V j) (fun i => d i*b)
    have ht (i : ι) (hi : i ∈ S) := a.add _ _ (hd i hi).1 hb
    have hu := hf a List.mem_cons_self
    have hz (j : ℕ) (hj : j < a.level b) : J j = 0 := by
      have he : V j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hl⟩ := mem_filter.mp hi
        rw [ht i hi] at hl
        omega
      simp [J,he,density,flag,avg_const]
    have hj (j : ℕ) : J (j + a.level b) = wt c b * F j := by
      have he : V (j+a.level b) = T j := by
        ext i
        simp only [V,T,mem_filter]
        exact and_congr_right fun hi => by rw [ht i hi,Nat.add_le_add_iff_right]
      unfold J F
      rw [he]
      exact ih _ (fun i hi => ⟨(hd i (mem_filter.mp hi).1).1,
        fun t h => (hd i (mem_filter.mp hi).1).2 t (List.mem_cons_of_mem _ h)⟩)
          (fun t h => hf t (List.mem_cons_of_mem _ h))
    have hh (j : ℕ) (hj : a.cap - a.level b ≤ j) : T j = S := by
      refine filter_eq_self.mpr fun i hi => ?_
      have hl := (hd i hi).2 a List.mem_cons_self
      rw [ht i hi] at hl
      omega
    have hsf : geometric a.r (a.cap - a.level b) F = geometric a.r a.cap F :=
      cap_eq (Nat.sub_le _ _) F (fun j hj => by unfold F;rw [hh j hj,hh _ le_rfl])
    have hv : density (a::c) S (fun i => d i*b) = geometric a.r a.cap J := by
      simp only [J,V,density,avg,Pass,mem_filter,and_assoc]
    have hw : density (a::c) S d = geometric a.r a.cap F := by
      simp only [F,T,density,avg,Pass,mem_filter,and_assoc]
    rw [hv,hw,geo_shift hu.le (fun j => wt c b * F j) J hz hj,geo_scale,hsf]
    simp only [wt,List.map_cons,List.prod_cons,mul_assoc]

end HerzogSchonheim.Exponents
