import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Polya.GramSemantics

noncomputable section
namespace Polya.GramReplay

/-- Box constraints on shifted moments. The distinguished fixed coordinate
is the bin volume locally and the unit coordinate globally. -/
structure MomentBox (basis : Basis) (x : Nat → ℝ) (mass volume : ℝ) : Prop where
  fixed : x basis.cash = volume
  mass_value : x basis.mass = mass
  bound : ∀ i, i ≠ basis.cash → |x i| ≤ mass
  pos : ∀ i ∈ basis.positive, 0 ≤ x i

def modalCoefficients (m : Basis) (v : Vector) : List Int :=
  m.rows.map fun ts => ts.foldl (fun s t => s+t.2*(v[t.1]?.getD 0)) 0

def modalValue (m : Basis) (v : Vector) (x : Nat → ℝ) :=
  (((modalCoefficients m v).zipIdx).map (fun (t,i) => (t:ℝ)*x i)).sum

private def charge (m : Basis) (t : Int × Nat) : Int :=
  if t.2 == m.cash then 0 else if t.2 == m.mass then t.1 else
    if m.positive.contains t.2 then max 0 t.1 else (t.1.natAbs:Int)

private theorem component_le {m : Basis} {x : Nat → ℝ} {M V : ℝ} (hb : MomentBox m x M V)
    (t : Int × Nat) : (t.1:ℝ)*x t.2 ≤
      (if t.2 = m.cash then (t.1:ℝ)*V else 0) + (charge m t:ℝ)*M := by
  obtain ⟨c,i⟩ := t
  simp only [charge]
  by_cases hc : i = m.cash
  · simp [hc,hb.fixed]
  by_cases hm : i = m.mass
  · simp [hc,hm,hb.mass_value,show m.mass ≠ m.cash by simpa [hm] using hc]
  have bound := abs_le.mp (hb.bound i hc)
  by_cases hi : i ∈ m.positive
  · simp [hc,hm,hi]
    by_cases h : 0 ≤ c
    · have h' : (0:ℝ) ≤ c := by exact_mod_cast h
      simpa [h,h'] using mul_le_mul_of_nonneg_left bound.2 h'
    · have h' : (c:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      simpa [max_eq_left (le_of_not_ge h),max_eq_left h'] using
        mul_nonpos_of_nonpos_of_nonneg h' (hb.pos i hi)
  · simp only [hc,hm,hi,List.contains_iff_mem,Bool.false_eq_true,if_false,Int.cast_natCast,zero_add]
    calc
      _ ≤ |(c:ℝ)*x i| := le_abs_self _
      _ = |(c:ℝ)| * |x i| := abs_mul _ _
      _ ≤ |(c:ℝ)| * M := mul_le_mul_of_nonneg_left (hb.bound _ hc) (abs_nonneg _)
      _ = _ := by simp [charge,hc,hm,hi]

private theorem fixed_sum (l : List Int) (m i : Nat) (V : ℝ) :
    ((l.zipIdx i).map (fun (t,k) => if k=m then (t:ℝ)*V else 0)).sum =
      if i ≤ m then ((l[m-i]?.getD 0: Int):ℝ)*V else 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    by_cases h : i=m
    · simp [h]
    by_cases h' : i ≤ m
    · obtain ⟨e,he⟩ : ∃ e, m-i=e+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hd : m-(i+1)=e := by omega
      simp [h,h',show i+1 ≤ m by omega,he,hd]
    · simp [h,h',show ¬i+1 ≤ m by omega]

theorem modal_support {m : Basis} (v : Vector) {x : Nat → ℝ} {M V : ℝ}
    (hb : MomentBox m x M V) :
    modalValue m v x ≤ ((support m v).1:ℝ)*V + ((support m v).2:ℝ)*M := by
  let l := modalCoefficients m v
  have boundList (ts : List (Int × Nat)) :
      (ts.map (fun t => (t.1:ℝ)*x t.2)).sum ≤
      (ts.map (fun t => (if t.2=m.cash then (t.1:ℝ)*V else 0)+(charge m t:ℝ)*M)).sum := by
    induction ts with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons,List.sum_cons]; exact add_le_add (component_le hb hd) ih
  have hp := boundList l.zipIdx
  have hc : (support m v).2 = (l.zipIdx.map (charge m)).sum := by
    change l.zipIdx.foldl _ 0 = _
    have go (ts : List (Int × Nat)) (a : Int) :
        ts.foldl (fun s (x,i) => if i == m.cash then s else s +
          (if i == m.mass then x else if m.positive.contains i then max 0 x else (x.natAbs:Int))) a =
          a+(ts.map (charge m)).sum := by
      induction ts generalizing a with
      | nil => simp
      | cons hd tl ih =>
        obtain ⟨x,i⟩ := hd
        simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,charge]
        split <;> simp_all [add_assoc]
    simpa using go l.zipIdx 0
  rw [hc]
  change ((l.zipIdx.map _).sum : ℝ) ≤ ((l[m.cash]?.getD 0:Int):ℝ)*V + _
  convert hp using 1
  rw [List.sum_map_add, fixed_sum]
  simp only [Nat.zero_le,if_true,Nat.sub_zero]
  congr 1
  induction l.zipIdx with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul]; linarith

end Polya.GramReplay
