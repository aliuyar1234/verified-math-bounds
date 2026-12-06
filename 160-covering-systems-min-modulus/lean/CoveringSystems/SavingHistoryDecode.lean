import CoveringSystems.SavingProfileWindow

namespace CoveringSystems.SavingLedger.Core
open DivisorModel PrimeIndex Census.Summary

def strip (q : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (n,0)
  | fuel+1,n => if n%q=0 then let z:=strip q fuel (n/q); (z.1,z.2+1) else (n,0)

private theorem strip_powers {q n : Nat} (prime : 1<q) (fresh : ¬q∣n) (e fuel : Nat) (room : e≤fuel) :
    strip q fuel (n*q^e)=(n,e) := by
  induction e generalizing fuel with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]; cases fuel with
    | zero => rfl
    | succ k => rw [strip,ite_eq_right (fun h => fresh (Nat.dvd_of_mod_eq_zero h))]
  | succ e ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have eq : n*q^(e+1)=(n*q^e)*q := by rw [Nat.pow_succ,Nat.mul_assoc]
      rw [eq,strip,ite_eq_left (Nat.mul_mod_left ..),Nat.mul_div_cancel _ (by omega),ih k (by omega)]

theorem History.contains_key {ps n ds} (h : History ps n ds) : n∈ds := by
  induction h with
  | start => simp
  | @advance ps n ds hist q e old =>
    cases e with
    | zero => simpa [extend] using old
    | succ e => exact List.mem_append_right _ (List.mem_map.mpr ⟨n,old,rfl⟩)

def decode : List Nat → Nat → List Nat
  | [],_ => [1]
  | q::old,n => let z:=strip q n.log2 n; extend q (decode old z.1) z.2

theorem History.decode_eq {ps n ds} (h : History ps n ds) (pr : ∀ q∈ps,IsPrime q) (order : ps.Pairwise (·<·)) :
    decode ps.reverse n=ds := by
  induction h with
  | start => rfl
  | @advance ps n ds hist q e ih =>
    have pair:=List.pairwise_append.mp order
    have early (p : Nat) (hp : p∈ps) := pr p (List.mem_append_left [q] hp)
    have big:=pr q (by simp)
    have reg:=history_regular hist early pair.1 (q:=q) (fun p hp => pair.2.2 p hp q (by simp))
    have gcd:=reg.fresh q (Nat.le_refl _) big n hist.contains_key
    have fresh : ¬q∣n := by intro dvd; have eq:=Nat.gcd_eq_left dvd; change Nat.gcd q n=1 at gcd; have := big.two; omega
    have positive:=reg.positive n hist.contains_key
    have room : e≤(n*q^e).log2 := by
      apply (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos positive (Nat.pow_pos (by have := big.two; omega))))).mpr
      exact Nat.le_trans (Nat.pow_le_pow_left big.two _) (by simpa using Nat.mul_le_mul_right (q^e) (show 1≤n by omega))
    rw [List.reverse_append]; change extend q (decode ps.reverse (strip q (n*q^e).log2 (n*q^e)).1) (strip q (n*q^e).log2 (n*q^e)).2=_
    rw [strip_powers big.two fresh e _ room]; exact congrArg (fun xs => extend q xs e) (ih early pair.1)

def countsFromMask (bits m : Nat) := ((List.range m).map (fun i => HeightAtoms.field 1 bits i)).sum

def narrow (mask h cut : Nat) (ds : List Nat) := ds.length=h ∧ ∀ m,m≤cut → upTo ds m=countsFromMask mask m

theorem from_decode {ps n ds} (hist : History ps n ds) (pr : ∀ q∈ps,IsPrime q) (order : ps.Pairwise (·<·))
    {mask h cut} (ck : (decide ((decode ps.reverse n).length=h) && rangeOK (fun m => decide (upTo (decode ps.reverse n) m=countsFromMask mask m)) 0 (cut+1))=true) :
    narrow mask h cut ds := by
  rw [hist.decode_eq pr order] at ck; obtain ⟨H,C⟩:=Bool.and_eq_true_iff.mp ck
  exact ⟨of_decide_eq_true H,fun m le => of_decide_eq_true (each C m (by omega))⟩

end CoveringSystems.SavingLedger.Core
