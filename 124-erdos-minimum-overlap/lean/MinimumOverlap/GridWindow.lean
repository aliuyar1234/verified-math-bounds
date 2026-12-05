import MinimumOverlap.RowEvaluation

namespace MinimumOverlap.Certificate.Forms.CutPacking
open MinimumOverlap.Certificate.Dual
open Packed
set_option maxRecDepth 8192

structure Window where
  plain : ℤ
  magnitude : ℕ
  code : ℤ
  deriving DecidableEq

def window (n : ℕ) (f : ℕ → ℤ) : Window :=
  ⟨((List.range (n+1)).map f).sum,((List.range (n+1)).map (fun k => (f k).natAbs)).sum,
    ((List.range (n+1)).map (fun k => f k*(place k:ℤ))).sum⟩

private theorem range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (g : ℕ → R) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  rw [← List.sum_toFinset _ List.nodup_range,show (List.range n).toFinset = Finset.range n by ext; simp]

def lagAt (m : Model) (b : Bool) (i k : ℕ) : ℤ :=
  m.lag[if b then m.n+i-k else m.n+k-i]?.getD 0

def roll (n : ℕ) (w : Window) (head last : ℤ) : Window :=
  ⟨head+w.plain-last,head.natAbs+w.magnitude-last.natAbs,
   head+(radix:ℤ)*(w.code-last*(place n:ℤ))⟩

theorem window_step (m : Model) (b : Bool) (i : ℕ) (hi : i<m.n) :
    window m.n (lagAt m b (i+1)) = roll m.n (window m.n (lagAt m b i)) (lagAt m b (i+1) 0) (lagAt m b i m.n) := by
  have E (k : ℕ) : lagAt m b (i+1) (k+1)=lagAt m b i k := by
    unfold lagAt; cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> congr 2 <;> omega
  have plain (g : ℕ → ℤ) : (∑ k ∈ Finset.range (m.n+1), g k) = (∑ k ∈ Finset.range m.n, g k)+g m.n := Finset.sum_range_succ ..
  have Q (k : ℕ) : place (k+1) = radix*place k := by simp [place,radix,Nat.shiftLeft_eq,Nat.mul_add,pow_add,Nat.mul_comm]
  unfold window roll; simp only [range_sum]
  congr 1
  · rw [Finset.sum_range_succ' (lagAt m b (i+1)),plain (lagAt m b i)]
    simp_rw [E]; ring
  · rw [Finset.sum_range_succ' (fun k => (lagAt m b (i+1) k).natAbs),Finset.sum_range_succ (fun k => (lagAt m b i k).natAbs)]
    simp_rw [E]; omega
  · rw [Finset.sum_range_succ' (fun k => lagAt m b (i+1) k*(place k:ℤ)),plain (fun k => lagAt m b i k*(place k:ℤ))]
    simp only [E,Q,Nat.cast_mul,show place 0=1 by rfl,Nat.cast_one,mul_one,add_sub_cancel_right]
    rw [Finset.mul_sum,add_comm _ (lagAt m b (i+1) 0)]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring

private theorem stats_fields (xs : List Stats) :
    (total xs).code = (xs.map Stats.code).sum ∧ (total xs).budget = (xs.map Stats.budget).sum ∧
    (total xs).fits = xs.all Stats.fits := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    change (a.add (total xs)).code = _ ∧ (a.add (total xs)).budget = _ ∧ (a.add (total xs)).fits = _
    simp [Stats.add,ih.1,ih.2.1,ih.2.2]

def signCode (b : Bool) : ℤ := if b then 2 else -2

private theorem cell_fields (n k : ℕ) (hn : 0<n) (hk : k≤n) (b : Bool) :
    let s := inspect (n+3) (cellForm n k (!b))
    s.code = (2+(if k=0 then (-1-2*(radix:ℤ)) else 0)+(if k=n then (-1+2*(radix:ℤ)) else 0)) +
      signCode b*(radix:ℤ)^2*(place k:ℤ) ∧
    s.budget = 4+(if k=0 then 1 else 0)+(if k=n then 1 else 0) ∧ s.fits=true := by
  have e0 : place 0=1 := rfl
  have e1 : place 1=radix := rfl
  have e2 (i : ℕ) : (place (i+2):ℤ)=(radix:ℤ)^2*(place i:ℤ) := by
    simp [place,radix,Nat.shiftLeft_eq,Nat.mul_add,pow_add,pow_mul,mul_comm]
  have zeroFit : 0<n+3 := by omega
  have oneFit : 1<n+3 := by omega
  by_cases z : k=0
  · subst k
    have ep := e2 0
    simp only [Nat.zero_add,e0,Nat.cast_one,mul_one] at ep
    cases b <;> norm_num [inspect,cellForm,twiceCap,coord,Terms.eval,Terms.budget,signCode,hn.ne,e0,e1,ep,zeroFit,oneFit] <;> try omega
  · by_cases q : k=n
    · subst k
      have K : n+2<n+3 := by omega
      cases b <;> simp only [inspect,cellForm,twiceCap,coord,Terms.eval,Terms.budget,signCode,z,ite_false,ite_true,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,List.all_cons,List.all_nil,decide_eq_true K,decide_eq_true zeroFit,
        decide_eq_true oneFit,Int.cast_id,add_zero,Bool.and_true,e0,e1,
        Nat.cast_one,one_mul,e2 n] <;> constructor <;> first | (solve | decide) | (solve | simp) | ring
    · have K : k+2<n+3 := by omega
      cases b <;> simp only [inspect,cellForm,twiceCap,coord,Terms.eval,Terms.budget,signCode,z,q,ite_false,ite_true,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,List.all_cons,List.all_nil,decide_eq_true K,decide_eq_true zeroFit,Int.cast_id,
        add_zero,Bool.and_true,e0,Nat.cast_one,e2 k] <;>
        constructor <;> first | (solve | decide) | (solve | simp) | ring

def fromWindow (_n : ℕ) (b : Bool) (w : Window) (head last : ℤ) : Stats :=
  ⟨2*w.plain + head*(-1-2*(radix:ℤ)) + last*(-1+2*(radix:ℤ)) + (signCode b*(radix:ℤ)^2)*w.code,
   4*w.magnitude+head.natAbs+last.natAbs,true⟩

private theorem stats_ext {s t : Stats} (hc : s.code=t.code) (hb : s.budget=t.budget) (hf : s.fits=t.fits) : s=t := by
  cases s; cases t; simp_all

theorem grid_window (m : Model) (hn : 0<m.n) (b : Bool) (i : ℕ) :
    gridInner m (m.n+3) i b = fromWindow m.n b (window m.n (lagAt m b i)) (lagAt m b i 0) (lagAt m b i m.n) := by
  let f := lagAt m b i
  let s k := (inspect (m.n+3) (cellForm m.n k (!b))).smul (f k)
  have ss := stats_fields ((List.range (m.n+1)).map s)
  change (total ((List.range (m.n+1)).map s)) = _
  apply stats_ext
  · rw [ss.1,List.map_map,range_sum]; unfold fromWindow window; simp only [range_sum]
    change (∑ k ∈ Finset.range (m.n+1), (s k).code) = _
    have E (k : ℕ) (hk : k∈Finset.range (m.n+1)) : (s k).code =
        2*f k+(if k=0 then f k*(-1-2*(radix:ℤ)) else 0)+(if k=m.n then f k*(-1+2*(radix:ℤ)) else 0)+
        (signCode b*(radix:ℤ)^2)*(f k*(place k:ℤ)) := by
      change f k*(inspect _ _).code=_
      rw [(cell_fields m.n k hn (by simpa using hk) b).1]; split_ifs <;> ring
    rw [Finset.sum_congr rfl E]; simp [Finset.sum_add_distrib,← Finset.mul_sum,f]
  · rw [ss.2.1,List.map_map,range_sum]; unfold fromWindow window; simp only [range_sum]
    change (∑ k ∈ Finset.range (m.n+1), (s k).budget) = _
    have E (k : ℕ) (hk : k∈Finset.range (m.n+1)) : (s k).budget =
        4*(f k).natAbs+(if k=0 then (f k).natAbs else 0)+(if k=m.n then (f k).natAbs else 0) := by
      change (f k).natAbs*(inspect _ _).budget=_
      rw [(cell_fields m.n k hn (by simpa using hk) b).2.1]; split_ifs <;> ring
    rw [Finset.sum_congr rfl E]; simp [Finset.sum_add_distrib,← Finset.mul_sum,f]
  · rw [ss.2.2]; apply List.all_eq_true.mpr
    intro x hx; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact (cell_fields m.n k hn (by simpa using hk) b).2.2

def correctWindow (m : Model) (W : Bool → ℕ → Window) (i : ℕ) : Bool :=
  let checkSide b := if i=0 then W b i == window m.n (lagAt m b 0) else
       W b i == roll m.n (W b (i-1)) (lagAt m b i 0) (lagAt m b (i-1) m.n)
  checkSide false && checkSide true

theorem checked_windows (m : Model) (W : Bool → ℕ → Window)
    (checks : GramRows.consecutive (fun i => correctWindow m W i=true) (m.n+1) 0) (b : Bool) (i : ℕ) (hi : i≤m.n) :
    W b i=window m.n (lagAt m b i) := by
  induction i with
  | zero =>
    have H := GramRows.consecutive_sound _ (m.n+1) 0 checks 0 (by omega)
    simp only [Nat.zero_add,correctWindow,ite_true,Bool.and_eq_true,beq_iff_eq] at H
    cases b <;> first | exact H.1 | exact H.2
  | succ i ih =>
    have H := GramRows.consecutive_sound _ (m.n+1) 0 checks (i+1) (by omega)
    simp only [Nat.zero_add,correctWindow,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Bool.and_eq_true,beq_iff_eq] at H
    rw [window_step m b i (by omega),← ih (by omega)]
    cases b <;> first | exact H.1 | exact H.2

end MinimumOverlap.Certificate.Forms.CutPacking
