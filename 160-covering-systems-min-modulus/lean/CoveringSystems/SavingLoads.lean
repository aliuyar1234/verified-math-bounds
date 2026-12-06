import CoveringSystems.SavingSaturated

namespace CoveringSystems.SavingLedger.Core
open DivisorModel PrimeStage

theorem History.pos {ps n ds} (h : History ps n ds) (stage : ∀ q∈ps,0<q) :
    0<n ∧ ∀ d∈ds,0<d := by
  induction h with
  | start => simp
  | @advance ps n ds h p e ih =>
    have hp := stage p (by simp)
    obtain ⟨pn,pd⟩ := ih (fun q hq => stage q (by simp [hq]))
    exact ⟨Nat.mul_pos pn (Nat.pow_pos hp),positive_extend hp pd e⟩

def paths : List Nat → Nat → (List Nat → Bool) → Bool
  | [],n,test => n != 1 || test [1]
  | q::old,n,test => (List.range 14).all fun e => n%q^e != 0 ||
      paths old (n/q^e) (fun ds => test (extend q ds e))

theorem paths_sound {ps n ds} (history : History ps n ds) (stages : ∀ q∈ps,2≤q) (small : n<13225)
    (test : List Nat → Bool) (all : paths ps.reverse n test=true) : test ds=true := by
  induction history generalizing test with
  | start => simpa [paths] using all
  | @advance ps n ds hist q e ih =>
    have hq := stages q (by simp)
    have old := fun v hv => stages v (List.mem_append_left [q] hv)
    have hn := (hist.pos (fun v hv => Nat.lt_of_lt_of_le (by decide : 0<2) (old v hv))).1
    have powPos : 0<q^e := Nat.pow_pos (by omega)
    have le : q^e≤n*q^e := by simpa using Nat.mul_le_mul_right (q^e) (show 1≤n by omega)
    have bound : e<14 := by
      apply Classical.byContradiction; intro he
      have hh := Nat.le_trans (Nat.pow_le_pow_left hq 14) (Nat.pow_le_pow_right (by omega : 0<q) (by omega : 14≤e))
      omega
    rw [List.reverse_append] at all
    have H := List.all_eq_true.mp all e (List.mem_range.mpr bound)
    have key : n*q^e/q^e=n := Nat.mul_div_cancel _ powPos
    have modz : n*q^e%q^e=0 := Nat.mul_mod_left .. 
    have valid := (Bool.or_eq_true_iff.mp H).resolve_left (by simp [modz])
    rw [key] at valid
    exact ih old (Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left n (show 1≤q^e by omega)) small) _ valid

def numer (p d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if 13225≤d*p then p^k else 0)+numer p (d*p) k

private theorem finite_num (b : PrimeStage) (d k : Nat) :
    Geometric.finite 13225 d b.prime b.u k*((b.prime^k:Nat):Rat)=(numer b.prime d k:Rat) := by
  induction k generalizing d with
  | zero => simp [Geometric.finite,numer]
  | succ k ih =>
    rw [Geometric.finite_step,Nat.pow_succ,Rat.natCast_mul,numer,Rat.natCast_add]
    have factor : (b.prime:Rat)*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by have := b.oneLt; omega)))
    have eq (x : Rat) : b.u*x*(((b.prime^k:Nat):Rat)*(b.prime:Rat))=x*((b.prime^k:Nat):Rat) := by
      calc
        _ = ((b.prime:Rat)*b.u)*(x*((b.prime^k:Nat):Rat)) := by grind only
        _ = _ := by rw [factor,Rat.one_mul]
    rw [eq,Rat.add_mul,ih]
    split <;> simp [*,Rat.one_mul,Rat.zero_mul]

private theorem finite_order (b : PrimeStage) (d k l : Nat) (le : k≤l) :
    Geometric.finite 13225 d b.prime b.u k≤Geometric.finite 13225 d b.prime b.u l := by
  induction k generalizing d l with
  | zero => exact weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [Geometric.finite_step,Geometric.finite_step]
      apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt b.u_pos)
      have := ih (d*b.prime) l (by omega); grind only

def lowerLoad (p : Nat) (ds : List Nat) := linearValue (fun d => (numer p d 60:Rat)/((p^60:Nat):Rat)) ds

private theorem load_range (b : PrimeStage) (depth : 60≤b.depth) (ds : List Nat) (pos : ∀ d∈ds,0<d) :
    lowerLoad b.prime ds≤linearValue (fun d => localLoad 13225 d b) ds ∧
    linearValue (fun d => localLoad 13225 d b) ds≤linearValue (idealColumn b) ds := by
  constructor
  · apply FixedLaw.sum_bound; intro d _
    have dp := Rat.natCast_pos.mpr (Nat.pow_pos (by have := b.oneLt; omega : 0<b.prime) (n:=60))
    have F := finite_num b d 60
    have same : (numer b.prime d 60:Rat)/((b.prime^60:Nat):Rat)=Geometric.finite 13225 d b.prime b.u 60 := by
      rw [← F,Rat.mul_div_cancel (Rat.ne_of_gt dp)]
    rw [same]; exact finite_order b d 60 (b.depth+1) (by omega)
  · exact FixedLaw.sum_bound (fun d hd => Early.columnAt_bound b (pos d hd) 14 (b.depth+1))

def densityCheck (b : PrimeStage) (ds : List Nat) (e : Endpoints) :=
  let lo := lowerLoad b.prime ds
  let hi := linearValue (idealColumn b) ds
  let g := Fibre.goodDensity b.δ
  let w := Fibre.cap b.δ*b.u*(D:Rat)
  decide ((e.goodLo:Rat)≤g lo*b.u*(D:Rat) ∧ g hi*b.u*(D:Rat)≤(e.goodHi:Rat) ∧ e.goodHi≤D ∧
    (e.fullLo:Rat)≤w ∧ w≤(e.fullHi:Rat) ∧ e.fullHi≤D ∧ (e.discount:Rat)≤(Fibre.cap b.δ-g hi)*(D:Rat) ∧
    (e.penalty:Rat)≤(A:Rat)*Bellman.penalty b.δ hi)

private theorem penalty_mono {l h δ : Rat} (le : l≤h) (small : δ<1) : Bellman.penalty δ h≤Bellman.penalty δ l := by
  have C := Rat.le_of_lt (Fibre.cap_pos small)
  have diff := Rat.mul_le_mul_of_nonneg_right le C
  unfold Bellman.penalty Fibre.charge
  split <;> split <;> (rename_i h1 h2; first | (have := Rat.mul_le_mul_of_nonneg_right h1 C; grind only) | (have := Rat.mul_le_mul_of_nonneg_right h2 C; grind only) | grind only)

def Response (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) (v : Nat) :=
  (v:Rat)≤(A:Rat)*(b.u*(mass (Exponent.positiveLaw b.u b.depth)
    (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds))

theorem local_of_check {b : PrimeStage} {bs : List PrimeStage} {ds : List Nat} (depth : 60≤b.depth)
    (positive : ∀ d∈ds,0<d) {e : Endpoints} {v : Nat} (ok : densityCheck b ds e=true)
    (resp : Response b bs ds v) : Local b bs ds e v := by
  obtain ⟨l,h⟩ := load_range b depth ds positive
  have gL := Fibre.density_mono b.delta_lt l
  have gH := Fibre.density_mono b.delta_lt h
  have mul {x y : Rat} (le : x≤y) := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt b.u_pos)) (Rat.natCast_nonneg (a:=D))
  obtain ⟨glo,ghi,gcap,flo,fhi,fcap,disc,pen⟩ := of_decide_eq_true ok
  have sd := Rat.mul_le_mul_of_nonneg_right gH (Rat.natCast_nonneg (a:=D))
  have sp := Rat.mul_le_mul_of_nonneg_left (penalty_mono h b.delta_lt) (Rat.natCast_nonneg (a:=A))
  refine ⟨resp,Rat.le_trans glo (mul gL),Rat.le_trans (mul gH) ghi,gcap,flo,fhi,fcap,?_,Rat.le_trans pen sp⟩
  grind only

end CoveringSystems.SavingLedger.Core
