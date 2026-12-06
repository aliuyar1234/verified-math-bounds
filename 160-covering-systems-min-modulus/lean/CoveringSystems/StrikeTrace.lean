import CoveringSystems.StrikePrice

namespace CoveringSystems.StrikeGrid
open DivisorModel

def check (r s : Row) (p a : Nat) :=
  decide (nextMean r p a ≤ s.mean ∧ nextCost r p a ≤ s.cost) &&
    (List.range width).all (fun t => decide (cell r p a t ≤ get s t))

theorem check_sound {r s : Row} {p a : Nat} (h : check r s p a=true) : Checks r s p a := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hm,hc⟩ := of_decide_eq_true h0
  exact ⟨hm,hc,fun t ht => of_decide_eq_true (List.all_eq_true.mp h1 t (List.mem_range.mpr ht))⟩

def checkRange (r s : Row) (p a start len : Nat) :=
  (List.range' start len).all fun t => decide (cell r p a t ≤ get s t)

theorem check_halves {r s : Row} {p a : Nat}
    (hm : decide (nextMean r p a ≤ s.mean ∧ nextCost r p a ≤ s.cost)=true)
    (lo : checkRange r s p a 0 250=true) (hi : checkRange r s p a 250 251=true) :
    Checks r s p a := by
  obtain ⟨hm,hc⟩ := of_decide_eq_true hm
  refine ⟨hm,hc,fun t ht => ?_⟩
  by_cases h : t<250
  · exact of_decide_eq_true (List.all_eq_true.mp lo t (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
  · exact of_decide_eq_true (List.all_eq_true.mp hi t (List.mem_range'_1.mpr ⟨by omega,by unfold width at ht; omega⟩))

inductive Trace : Row → List (Nat × Nat) → Row → Prop where
  | nil (r) : Trace r [] r
  | cons {r s z p a xs} : Checks r s p a → Trace s xs z → Trace r ((p,a)::xs) z

theorem Trace.append (h : Trace r xs s) (k : Trace s ys z) : Trace r (xs++ys) z := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)

def schedulePair (b : PrimeStage) : Nat × Nat := (b.prime,(R4.caps b.prime).val)

def rawSum (pre : List PrimeStage) : List PrimeStage → Rat
  | [] => 0
  | b::bs => (if 29 ≤ b.prime then raw pre b.prime (R4.caps b.prime).val else 0)+rawSum (pre++[b]) bs

def creditSum (pre : List PrimeStage) : List PrimeStage → Rat
  | [] => 0
  | b::bs => (if 29 ≤ b.prime then credit pre b.prime (R4.caps b.prime).val else 0)+creditSum (pre++[b]) bs

theorem trace_bound (h : Trace r xs z) (pre bs : List PrimeStage) (v : Valid pre r)
    (matchList : bs.map schedulePair=xs)
    (stages : ∀ b ∈ bs, b.prime ≤ 997 ∧ terms b.prime ≤ b.depth ∧
      b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000) :
    rawSum pre bs*(scale : Rat)+(r.cost : Rat) ≤ (z.cost : Rat) := by
  induction h generalizing pre bs with
  | nil =>
    cases bs with
    | nil => simp [rawSum,Rat.zero_mul,Rat.zero_add]
    | cons => simp at matchList
  | @cons r s z p a xs step _ ih =>
    cases bs with
    | nil => simp at matchList
    | cons b bs =>
      obtain ⟨pair,tail⟩ := List.cons.inj matchList
      obtain ⟨hp,ha⟩ := Prod.mk.inj pair
      subst p; subst a
      obtain ⟨small,depth,cap⟩ := stages b (by simp)
      have amax := Nat.le_of_lt_succ (R4.caps b.prime).isLt
      have valid := step_valid pre r s v b amax cap depth step
      have next := ih (pre++[b]) bs valid tail (fun q hq => stages q (by simp [hq]))
      have cost := Rat.natCast_le_natCast.mpr step.2.1
      by_cases hp : 29 ≤ b.prime
      · have hb := Nat.mul_le_mul amax (show b.prime-1 ≤ 996 by omega)
        have hwidth : (R4.caps b.prime).val*(b.prime-1)/10000+1 < width := by unfold width; omega
        have hprice := raw_bound v b.oneLt amax hwidth
        simp only [nextCost,ite_eq_left hp,Rat.natCast_add] at cost
        simp only [rawSum,ite_eq_left hp]; grind only
      · simp only [nextCost,ite_eq_right hp] at cost
        simp only [rawSum,ite_eq_right hp,Rat.zero_add]; grind only

theorem subtracted_scalar (pre bs : List PrimeStage)
    (stages : ∀ b ∈ bs, 29 ≤ b.prime ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000) :
    scalarCost 13225 (pre++bs) [1]+creditSum pre bs ≤ scalarCost 13225 pre [1]+rawSum pre bs := by
  induction bs generalizing pre with
  | nil => simp [creditSum,rawSum]
  | cons b bs ih =>
    obtain ⟨hp,hs⟩ := stages b (by simp)
    have h := scalar_with_credit pre b hp (Nat.le_of_lt_succ (R4.caps b.prime).isLt) hs
    have H := ih (pre++[b]) (fun q hq => stages q (by simp [hq]))
    rw [scalar_append 13225 pre [b],show scalarCost 13225 [b]=priced b from funext (scalar_single b)] at H
    rw [show pre++b::bs=(pre++[b])++bs by simp]
    simp only [creditSum,rawSum,ite_eq_left hp]; grind only

end CoveringSystems.StrikeGrid
