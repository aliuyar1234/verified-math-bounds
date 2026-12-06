import CoveringSystems.SavingSampling

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel Census.Summary

inductive Path (base : List Nat) : Nat → List Nat → List Nat → Prop where
  | start : Path base 1 [] base
  | advance {w hits ds} : Path base w hits ds → (q e : Nat) → 29≤q →
      Path base (w*(e+1)) (if e=0 then hits else hits++[q]) (extend q ds e)

private theorem upTo_nilcut {ds : List Nat} (pos : ∀ d ∈ ds,0<d) : upTo ds 0=0 := by
  apply List.countP_eq_zero.mpr; intro d hd
  intro eq; have := of_decide_eq_true eq; have := pos d hd; omega

private theorem two_layers {q m : Nat} (rough : 29≤q) (small : m<29^2) (ds : List Nat)
    (pos : ∀ d∈ds,0<d) (e : Nat) :
    upTo (extend q ds e) m=upTo ds m+(if e=0 then 0 else upTo ds (m/q)) := by
  induction e with
  | zero => simp [extend]
  | succ e ih =>
    rw [upTo_step ds _ _ _ (by omega),ih]
    cases e with
    | zero => simp
    | succ i =>
      have pow := Nat.le_trans (Nat.pow_le_pow_left rough 2) (Nat.pow_le_pow_right (by omega : 0<q) (by omega : 2≤i+1+1))
      rw [Nat.div_eq_of_lt (by omega : m<q^(i+1+1)),upTo_nilcut pos]; simp

theorem Path.positive {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d) : ∀ d∈ds,0<d := by
  induction path with
  | start => exact pos
  | advance _ q e h ih => exact positive_extend (by omega) ih e

theorem Path.hit_primes {base w hits ds} (path : Path base w hits ds) : ∀ q∈hits,29≤q := by
  induction path with
  | start => simp
  | advance _ q e h ih =>
    split
    · exact ih
    · intro r hr; rcases List.mem_append.mp hr with old|new
      · exact ih r old
      · have : r=q := List.mem_singleton.mp new; omega

theorem Path.shape {base w hits ds} (path : Path base w hits ds) : ds.length=base.length*w ∧ 2^hits.length≤w := by
  induction path with
  | start => simp
  | @advance w hits ds hist q e h ih =>
    rw [length_extend,ih.1,Nat.mul_assoc]
    by_cases zero : e=0
    · simpa only [zero,ite_true,Nat.zero_add,Nat.mul_one,true_and] using ih.2
    · rw [ite_eq_right zero,List.length_append]; simp only [List.length_cons,List.length_nil,Nat.zero_add,true_and,Nat.pow_succ]
      exact Nat.mul_le_mul ih.2 (by omega)

theorem Path.count {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d)
    (m : Nat) (small : m<29^2) : upTo ds m=upTo base m+(hits.map (fun q => upTo base (m/q))).sum := by
  induction path generalizing m with
  | start => simp
  | @advance w hits ds hist q e h ih =>
    rw [two_layers h small ds (hist.positive pos) e,ih m small]
    by_cases zero : e=0
    · simp [zero]
    · have low : m/q<29 := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<q)).2
        have := Nat.mul_le_mul_left 29 h; omega
      have empty (rs : List Nat) (wide : ∀ r∈rs,29≤r) : (rs.map (fun r => upTo base (m/q/r))).sum=0 := by
        induction rs with
        | nil => rfl
        | cons r rs step =>
          have R := wide r (by simp); have ih' := step (fun t ht => wide t (by simp [ht]))
          simp only [List.map_cons,List.sum_cons,ih',Nat.div_eq_of_lt (show m/q<r by omega),upTo_nilcut pos,Nat.add_zero]
      have balance := ih (m/q) (by omega)
      rw [empty hits hist.hit_primes,Nat.add_zero] at balance
      simp only [ite_eq_right zero,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero,balance,Nat.add_assoc]

private theorem natSum_le (f : Nat → Nat) (t : Nat) (xs : List Nat) (le : ∀ q∈xs,f q≤t) :
    (xs.map f).sum≤xs.length*t := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have a := le q (by simp); have b := ih (fun r hr => le r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_one_mul]; omega

theorem count_order {ds : List Nat} {s t : Nat} (le : s≤t) : upTo ds s≤upTo ds t := by
  induction ds with
  | nil => simp [upTo]
  | cons d ds ih =>
    unfold upTo at *; simp only [List.countP_cons]; split <;> split <;> simp_all <;> omega

theorem Path.upper {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d)
    (m k : Nat) (small : m<29^2) (height : w<2^(k+1)) :
    upTo ds m≤upTo base m+k*upTo base (m/29) := by
  rw [path.count pos m small]
  have low : hits.length≤k := by
    apply Classical.byContradiction; intro n
    have H := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤hits.length)
    have := path.shape.2; omega
  have B := natSum_le (fun q => upTo base (m/q)) _ hits (fun q hq =>
    count_order (Nat.div_le_div_left (path.hit_primes q hq) (by decide : 0<29)))
  exact Nat.add_le_add_left (Nat.le_trans B (Nat.mul_le_mul_right _ low)) _

end CoveringSystems.SavingLedger.RoughStage
