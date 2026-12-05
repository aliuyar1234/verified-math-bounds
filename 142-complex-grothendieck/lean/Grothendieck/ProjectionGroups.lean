import Grothendieck.PhysicalLines

open Finset
namespace Grothendieck.Harmonic

def projectionBits (N : ℕ) := 320*N+160
def projectionBias (N : ℕ) : ℤ := 2^(projectionBits N-1)

def groupRight (bits word : ℕ) : ℕ → ℕ → ℤ
  | 0,_ => 0
  | n+1,v => Radial.columnDigit word v+(groupRight bits word n (v+1) <<< bits)

def groupRepeat (bits : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => x+(groupRepeat bits x n <<< bits)

def groupProjection (N start size : ℕ) (cols : Array ℤ) (right : Array ℕ) : ℤ :=
  let bits := projectionBits N
  sumIndices (fun j => (cols[j]?.getD 0)*groupRight bits (right[j]?.getD 0) size start) 96+
    groupRepeat bits (fastOffset N+projectionBias N) size

def groupRead (N : ℕ) (w : ℤ) (i : ℕ) := (w >>> (projectionBits N*i))%(2:ℤ)^(projectionBits N)-projectionBias N

def FieldBound (N : ℕ) (cols : Array ℤ) := ∀ j : Fin 96,|cols[j.val]?.getD 0|≤productRadix^N

private theorem absRadialDigit (w v : ℕ) : |Radial.columnDigit w v|≤(2:ℤ)^115 := by
  let t := (w >>> (Radial.digitBits*v))%2^Radial.digitBits
  have hh : t<2^116 := Nat.mod_lt _ (by decide)
  change |(t:ℤ)-2^115|≤2^115
  rw [abs_le]
  norm_num at hh ⊢
  omega

set_option exponentiation.threshold 800 in
private theorem offset_small (n : ℕ) : 0≤offset productRadix productBias n ∧ offset productRadix productBias n<productRadix^n := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [offset,pow_succ']
    have hr : 0≤productRadix := by decide
    have hb : 0≤productBias := by decide
    have hb' : productBias<productRadix := by decide
    have hh := mul_le_mul_of_nonneg_left (show offset productRadix productBias n≤productRadix^n-1 by omega) hr
    constructor
    · exact add_nonneg hb (mul_nonneg hr ih.1)
    · linarith

private theorem column_bound (N : ℕ) (cols : Array ℤ) (right : Array ℕ) (h : FieldBound N cols) (v : ℕ) :
    |columnSum N cols right v|<projectionBias N := by
  have hsum : |∑ j∈range 96,(cols[j]?.getD 0)*Radial.columnDigit (right[j]?.getD 0) v|≤
      96*(productRadix^N*(2:ℤ)^115) := by
    apply (abs_sum_le_sum_abs ..).trans
    have hh := sum_le_sum (s:=range 96) fun j hj =>
      (abs_mul (cols[j]?.getD 0) (Radial.columnDigit (right[j]?.getD 0) v)).le.trans
        (mul_le_mul (h ⟨j,mem_range.mp hj⟩) (absRadialDigit ..) (abs_nonneg _) (by unfold productRadix; positivity))
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using hh
  have hf := offset_small N
  have hx : projectionBias N=productRadix^N*2^159 := by
    simp only [projectionBias,projectionBits,show 320*N+160-1=320*N+159 by omega,pow_add,pow_mul,productRadix]
  unfold columnSum
  rw [sumIndices_eq,fastOffset_eq]
  apply (abs_add_le ..).trans_lt
  rw [abs_of_nonneg hf.1,hx]
  have hcoef : (96:ℤ)*2^115+1<2^159 := by decide
  have hpos : (0:ℤ)<productRadix^N := by unfold productRadix; positivity
  calc
    _ ≤ 96*(productRadix^N*2^115)+productRadix^N := add_le_add hsum hf.2.le
    _ = productRadix^N*(96*2^115+1) := by ring
    _ < _ := mul_lt_mul_of_pos_left hcoef hpos

private theorem group_step (N start n : ℕ) (cols : Array ℤ) (rs : Array ℕ) :
    groupProjection N start (n+1) cols rs=columnSum N cols rs start+projectionBias N+
      (2:ℤ)^(projectionBits N)*groupProjection N (start+1) n cols rs := by
  simp only [groupProjection,columnSum,sumIndices_eq,groupRight,groupRepeat,Int.shiftLeft_eq,mul_add,sum_add_distrib]
  rw [mul_sum]
  have hc : ∀ j∈range 96, (cols[j]?.getD 0)*(groupRight (projectionBits N) (rs[j]?.getD 0) n (start+1)*2^(projectionBits N))=
      2^(projectionBits N)*((cols[j]?.getD 0)*groupRight (projectionBits N) (rs[j]?.getD 0) n (start+1)) := by
    intro j _; ring
  rw [sum_congr rfl hc]
  ring

private theorem group_pack (N start n : ℕ) (cols : Array ℤ) (rs : Array ℕ) :
    let B : ℤ := 2^(projectionBits N)
    let l := List.ofFn (fun i : Fin n => columnSum N cols rs (start+i.val))
    groupProjection N start n cols rs=pack B l+offset B (projectionBias N) n := by
  intro B l
  induction n generalizing start with
  | zero => simp [l,groupProjection,groupRepeat,groupRight,sumIndices_eq,pack,offset]
  | succ n ih =>
    rw [group_step,ih (start+1)]
    simp only [l,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,pack,offset]
    simp only [Nat.add_right_comm start 1,Nat.add_assoc] 
    dsimp only [B]
    ring

theorem groupProjection_read (N start n : ℕ) (cols : Array ℤ) (right : Array ℕ)
    (h : FieldBound N cols) (j : Fin n) :
    groupRead N (groupProjection N start n cols right) j.val=columnSum N cols right (start+j.val) := by
  let B : ℤ := 2^(projectionBits N)
  let b := projectionBias N
  let l := List.ofFn (fun i : Fin n => columnSum N cols right (start+i.val))
  have hl : l.length=n := List.length_ofFn
  have hb : B=2*b := by
    change 2^(projectionBits N)=2*2^(projectionBits N-1)
    rw [← pow_succ',Nat.sub_add_cancel (by unfold projectionBits; omega)]
  have he (x : ℤ) (hx : x∈l) : 0≤x+b ∧ x+b<B := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    have hh := abs_lt.mp (column_bound N cols right h (start+i.val))
    rw [hb]
    dsimp [b] at *
    omega
  have hj : j.val<l.length := by simpa only [hl] using j.isLt
  have hh := unpack B b (by dsimp [B]; positivity) l he j.val hj
  rw [hl] at hh
  change _=columnSum N cols right (start+j.val)
  rw [group_pack]
  simpa only [groupRead,getDigit,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul,
    l,B,b,List.getElem_ofFn] using hh

end Grothendieck.Harmonic
