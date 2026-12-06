import CoveringSystems.CensusRangeSum
import CoveringSystems.SavingQuote

namespace CoveringSystems.SavingLedger.RoughStage
open Census.Summary HeightAtoms

def spanSum (f : Nat → Nat) (l u : Nat) := cumul f u-cumul f l

private theorem span_succ (f : Nat → Nat) {l u : Nat} (le : l≤u) :
    spanSum f l (u+1)=spanSum f l u+f u := by
  have h := cumul_mono f le; unfold spanSum; rw [cumul]; omega

private theorem span_join (f : Nat → Nat) {l m u : Nat} (le : l≤m) (hi : m≤u) :
    spanSum f l m+spanSum f m u=spanSum f l u := by
  have a:=cumul_mono f le; have b:=cumul_mono f hi; unfold spanSum; omega

private theorem span_nonempty {l u : Nat} (le : l≤u) (h wt price : Nat → Nat) (A B D : Nat)
    (points : ∀ i,l≤i → i<u → A*h i≤D*price i+B) :
    A*spanSum (fun i => wt i*h i) l u ≤ D*spanSum (fun i => wt i*price i) l u+B*spanSum wt l u := by
  induction le with
  | refl => simp [spanSum]
  | @step i li ih =>
    have I:=ih (fun t l h => points t l (by omega))
    have P := Nat.mul_le_mul_left (wt i) (points i li (by omega))
    rw [span_succ _ li,span_succ _ li,span_succ _ li,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    rw [Nat.mul_add] at P
    have H : A*(wt i*h i)≤D*(wt i*price i)+B*wt i := by
      calc
        _ = wt i*(A*h i) := by ac_rfl
        _ ≤ _ := P
        _ = _ := by congr 1 <;> ac_rfl
    omega

def affineMass (mass : PrefixMass) (l u A B : Nat) :=
  A*(mass.weighted u-mass.weighted l)-B*(mass.ordinary u-mass.ordinary l)

theorem affine_mass {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass} (valid : mass.Valid g wt)
    {l u A B D : Nat} (le : l≤u) (size : u≤g.size) (price : Nat → Nat)
    (points : ∀ i,l≤i → i<u → A*g.height i≤D*price i+B) :
    affineMass mass l u A B≤D*spanSum (fun i => (wt i/g.height i)*price i) l u := by
  have H := span_nonempty le g.height (fun i => wt i/g.height i) price A B D points
  unfold affineMass; rw [valid.weighted u size,valid.weighted l (by omega),valid.ordinary u size,valid.ordinary l (by omega)]
  unfold spanSum at H ⊢; omega

/-- The arithmetic price dominates an affine expression after the two rounding units in its intercept. -/
private theorem word_line (p h f s : Nat) (prime : 1<p) (height : h≤2^70) :
    W*(h*p^2)≤(word p h f s+2)*Rough.den p+W*missing p f s := by
  let raw:=h*p^2;let remove:=missing p f s;let den:=Rough.den p
  have denpos : 0<den := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have split := Nat.div_add_mod (W*(raw-remove)) den
  have rem := Nat.mod_lt (W*(raw-remove)) denpos
  have trunc : (W*(raw-remove)/den)≤(W*(raw-remove)/den-1)+1 := by omega
  have upper := Nat.mul_le_mul_right den trunc
  change W*raw≤(word p h f s+2)*den+W*remove
  rw [word,ite_eq_left height]
  change W*raw≤(W*(raw-remove)/den-1+2)*den+W*remove
  simp only [Nat.add_mul,Nat.one_mul] at upper ⊢
  have diff : W*raw≤W*(raw-remove)+W*remove := by rw [Nat.mul_sub]; omega
  rw [Nat.mul_comm den] at split; omega

def debit (p r : Nat) (counts : Nat → Nat) (v : Nat) :=
  W*missing p (counts (13224/p/r^v)) (counts (13224/p^2/r^v))+2*Rough.den p

private theorem col_line (p h r v : Nat) (counts : Nat → Nat) (prime : 1<p) (height : h≤2^70) :
    W*(h*p^2)≤col p h r counts v*Rough.den p+debit p r counts v := by
  have B:=word_line p h (counts (13224/p/r^v)) (counts (13224/p^2/r^v)) prime height
  rw [Nat.add_mul] at B; unfold debit col; omega

private theorem prefix_line (p h r j : Nat) (counts : Nat → Nat) (prime : 1<p) (height : h≤2^70) :
    (j+1)*(W*(h*p^2))≤colSum (col p h r counts) j*Rough.den p+colSum (debit p r counts) j := by
  induction j with
  | zero => simpa [colSum] using col_line p h r 0 counts prime height
  | succ j ih =>
    have H:=col_line p h r (j+1) counts prime height
    let C:=col p h r counts;let B:=debit p r counts;let R:=W*(h*p^2);let den:=Rough.den p
    change (j+1+1)*R≤(colSum C j+C (j+1))*den+(colSum B j+B (j+1))
    rw [Nat.add_one_mul (j+1) R,Nat.add_mul (colSum C j) (C (j+1)) den]; change (j+1)*R≤colSum C j*den+colSum B j at ih
    change R≤C (j+1)*den+B (j+1) at H; omega

private theorem hinge_floor (a x y : Nat) (cap : a≤5000) :
    min (10000*y) (10000*(x+y)-a*W) ≤ (hingeWord a x y+1)*(10000-a) := by
  let t:=min (10000*y) (10000*(x+y)-a*W)
  let d:=10000-a
  have val:=Nat.div_add_mod t d; have r:=Nat.mod_lt t (show 0<d by dsimp only [d]; omega)
  change t≤(t/d+1)*d; rw [Nat.add_one_mul,Nat.mul_comm (t/d)]; omega

structure Lines where
  slope1 : Nat
  cost1 : Nat
  slope2 : Nat
  cost2 : Nat
  divisor : Nat

def formula (p a h r j : Nat) (counts : Nat → Nat) : Lines :=
  let A:=10000*(W*(h*p^2))
  let D:=(10000-a)*Rough.den p
  ⟨A,10000*debit p r counts (j+1)+D,(j+2)*A,10000*colSum (debit p r counts) (j+1)+a*W*Rough.den p+D,D⟩

theorem formula_lower (p a h r j w : Nat) (counts : Nat → Nat) (prime : 1<p) (cap : a≤5000) (height : h*w≤2^70) :
    let F:=formula p a h r j counts
    min (F.slope1*w-F.cost1) (F.slope2*w-F.cost2)≤F.divisor*inc p a (h*w) r counts j := by
  let den:=Rough.den p; let c:=col p (h*w) r counts; let b:=debit p r counts
  let t:=colSum c j; let y:=c (j+1); let v:=inc p a (h*w) r counts j
  let A:=10000*(W*(h*p^2));let D:=(10000-a)*den
  have U:=Nat.mul_le_mul_left 10000 (col_line p (h*w) r (j+1) counts prime height)
  have V:=Nat.mul_le_mul_left 10000 (prefix_line p (h*w) r (j+1) counts prime height)
  have first : A*w≤(10000*y)*den+10000*b (j+1) := by
    rw [Nat.mul_add] at U
    calc
      _ = 10000*(W*((h*w)*p^2)) := by dsimp [A]; ac_rfl
      _ ≤ _ := U
      _ = _ := by dsimp [y,c,den,b]; congr 1; ac_rfl
  have second : (j+2)*A*w≤(10000*(t+y))*den+10000*colSum b (j+1) := by
    rw [Nat.mul_add] at V
    calc
      _ = 10000*((j+1+1)*(W*((h*w)*p^2))) := by dsimp [A]; ac_rfl
      _ ≤ _ := V
      _ = _ := by change 10000*((colSum c j+c (j+1))*den)+_= (10000*(colSum c j+c (j+1)))*den+_; rw [Nat.mul_assoc]
  have floor := Nat.mul_le_mul_right den (hinge_floor a t y cap)
  change min (10000*y) (10000*(t+y)-a*W)*den≤(v+1)*(10000-a)*den at floor
  have eq : (v+1)*(10000-a)*den=D*v+D := by dsimp [D]; rw [Nat.add_one_mul,Nat.add_mul]; congr 1; ac_rfl
  rw [eq] at floor
  change min (A*w-(10000*b (j+1)+D)) ((j+2)*A*w-(10000*colSum b (j+1)+a*W*den+D))≤D*v
  by_cases order : 10000*y≤10000*(t+y)-a*W
  · rw [Nat.min_eq_left order] at floor; omega
  · rw [Nat.min_eq_right (by omega : 10000*(t+y)-a*W≤10000*y),Nat.sub_mul] at floor; omega

end CoveringSystems.SavingLedger.RoughStage
