import Grothendieck.LeadingLookup
import Grothendieck.LeadingProjection

namespace Grothendieck.Harmonic.Leading

private def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n+f n

private theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n=∑ i∈Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

private def term (shift : ℕ → ℤ) (m : Bool) (i j : ℕ) : ℤ :=
  let sh := shift j
  let d := sh.natAbs*2048
  let e := ((edgeWord i).toNat+(edgeWord (i+1)).toNat)*32768
  let n := (2049*d+e)/(2*(d+e))
  (if sh<0 ∧ m=false then -(digit n m) else digit n m)*tickWord i m*tickWord j (!m)

def dot (shift : ℕ → ℤ) (m : Bool) : ℤ := total (fun i => total (term shift m i) 96) 96

theorem dot_correct (shift : ℕ → ℤ) (s : Array ℤ)
    (hs : ∀ i : Fin 96, shift i.val=s[i.val]?.getD 0) (m : Bool) :
    dot shift m=numerator directionTable s m := by
  simp only [dot,total_eq,numerator]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [hs j,tickWord_correct i,tickWord_correct j]
  have h₀ := edgeWord_correct i.castSucc
  have h₁ := edgeWord_correct i.succ
  change (edgeWord i.val).toNat=_ at h₀
  change (edgeWord (i.val+1)).toNat=_ at h₁
  dsimp only
  rw [h₀,h₁]
  have hh := fieldValue_correct s i.val j.val m
  have hfreq : (if m then 49 else 48:ℕ)=(frequency m).val := by cases m <;> rfl
  rw [hfreq] at hh
  rw [← hh]
  simp only [fieldValue,index,Fin.val_castSucc,Fin.val_succ]
  rw [show ∀ x : ℕ, 2*1024*x+x=2049*x from fun x => by omega]

def dot21 (m : Bool) : ℤ := if m then 193247114156368123772906281140128298840795240006 else 618066357280910157245876467460895638893038918977

set_option maxHeartbeats 0 in
private theorem checked21 : ∀ m : Bool, dot shift21 m=dot21 m := by decide +kernel

theorem box21 (m : Bool) : (box (dot21 m)).Contains (binProjection shifts21 0 (axis m) 0 (axis (!m))) := by
  rw [← checked21,dot_correct _ _ shift21_correct]
  exact projection_box _ _

def dot22 (m : Bool) : ℤ := if m then 197223300930979914188672582116505598302480545057 else 616818003107901141940283020299059495333403200664

set_option maxHeartbeats 0 in
private theorem checked22 : ∀ m : Bool, dot shift22 m=dot22 m := by decide +kernel

theorem box22 (m : Bool) : (box (dot22 m)).Contains (binProjection shifts22 0 (axis m) 0 (axis (!m))) := by
  rw [← checked22,dot_correct _ _ shift22_correct]
  exact projection_box _ _

def dot23 (m : Bool) : ℤ := if m then 643127888405550837963325470595674589337216121043 else 1247531467838957783983438026545048691514485145

set_option maxHeartbeats 0 in
private theorem checked23 : ∀ m : Bool, dot shift23 m=dot23 m := by decide +kernel

theorem box23 (m : Bool) : (box (dot23 m)).Contains (binProjection shifts23 0 (axis m) 0 (axis (!m))) := by
  rw [← checked23,dot_correct _ _ shift23_correct]
  exact projection_box _ _

def dot25 (m : Bool) : ℤ := if m then 189062276300770780505646750229260661072401393537 else 619376302766267484460344703607995838543050725809

set_option maxHeartbeats 0 in
private theorem checked25 : ∀ m : Bool, dot shift25 m=dot25 m := by decide +kernel

theorem box25 (m : Bool) : (box (dot25 m)).Contains (binProjection shifts25 0 (axis m) 0 (axis (!m))) := by
  rw [← checked25,dot_correct _ _ shift25_correct]
  exact projection_box _ _

def dot26 (m : Bool) : ℤ := if m then 196635888874522085476039801770563761290867744463 else 617003587784272163961416051651081308272440105981

set_option maxHeartbeats 0 in
private theorem checked26 : ∀ m : Bool, dot shift26 m=dot26 m := by decide +kernel

theorem box26 (m : Bool) : (box (dot26 m)).Contains (binProjection shifts26 0 (axis m) 0 (axis (!m))) := by
  rw [← checked26,dot_correct _ _ shift26_correct]
  exact projection_box _ _

end Grothendieck.Harmonic.Leading
