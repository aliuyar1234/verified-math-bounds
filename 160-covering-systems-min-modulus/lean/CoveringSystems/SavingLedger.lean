import CoveringSystems.FirstCredit
import CoveringSystems.FixedLaw

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

/-- Only the listed conditional positive exponents contribute to this lower row. -/
def positives (p : Nat) (row : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ((p-1)*row (i+1)+positives p row (i+1) k)/p

theorem positives_sound (b : PrimeStage) (f : Nat → Rat) (hf : ∀ e, 0≤f e)
    (row : Nat → Nat) (i k n : Nat) (hk : k≤n)
    (points : ∀ e, i<e → e≤i+k → (row e : Rat)≤f e) :
    (positives b.prime row i k : Rat) ≤ mass (Exponent.positiveLaw b.u n) (fun v => f (i+v)) := by
  have P : (b.prime : Rat)*b.u=1 :=
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by have := b.oneLt; omega)))
  have ht := congrArg (fun z : Nat => (z : Rat)) (show b.prime-1+1=b.prime by have := b.oneLt; omega)
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at ht
  induction k generalizing n i with
  | zero =>
    have H := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one n)
      (f := fun _ => 0) (fun v => hf (i+v))
    have Z := mass_mul_right (Exponent.positiveLaw b.u n) (fun _ => 1) 0
    simp only [Rat.mul_zero] at Z
    rw [Z] at H; exact H
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Exponent.positiveLaw,mass,Exponent.mass_map_scale _ (·+1) _ b.u]
      have h := ih (i+1) n (by omega) (by intro e h1 h2; exact points e (by omega) (by omega))
      have h1 := Rat.mul_le_mul_of_nonneg_left (points (i+1) (by omega) (by omega))
        (Rat.natCast_nonneg (a := b.prime-1))
      have he (x y : Rat) : ((1-b.u)*x+b.u*y)*(b.prime : Rat)=((b.prime-1 : Nat) : Rat)*x+y := by grind only
      apply FixedLaw.floor_bound (by have := b.oneLt; omega : 0 < b.prime)
      rw [he,Rat.natCast_add,Rat.natCast_mul]
      simp only [Nat.add_assoc,Nat.add_comm 1] at h ⊢
      grind only

def mix (D w x y : Nat) := ((D-w)*x+w*y)/D

private theorem mix_bound {D w x y : Nat} (hD : 0<D) (hw : w≤D) :
    (mix D w x y : Rat) ≤ Bellman.kernel ((w : Rat)/(D : Rat)) 1 x y := by
  apply FixedLaw.floor_bound hD
  have H := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hw)
  rw [Rat.natCast_add] at H
  have div := Rat.div_mul_cancel (a := (w : Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr hD))
  unfold Bellman.kernel
  simp only [Rat.mul_one,Rat.natCast_add,Rat.natCast_mul]
  have eqR (v : Rat) : ((1-v)*(x : Rat)+v*(y : Rat))*(D : Rat) =
      ((D : Rat)-v*(D : Rat))*(x : Rat)+(v*(D : Rat))*(y : Rat) := by grind only
  have hsub : ((D-w : Nat) : Rat)=(D : Rat)-(w : Rat) := by grind only
  rw [eqR,div,hsub]; exact Rat.le_refl

private theorem interval {D l h x y : Nat} {w : Rat}
    (hD : 0<D) (hl : (l : Rat)≤w*(D : Rat)) (hr : w*(D : Rat)≤(h : Rat)) (high : h≤D) :
    ((min (mix D l x y) (mix D h x y) : Nat) : Rat) ≤ Bellman.kernel w 1 x y := by
  have pos := Rat.natCast_pos.mpr hD
  have hl' : (l : Rat)/(D : Rat) ≤ w := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have hr' : w ≤ (h : Rat)/(D : Rat) := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  have hh : l≤h := Rat.natCast_le_natCast.mp (Rat.le_trans hl hr)
  have he := Bellman.endpoint_lower (u := 1) (x := (x : Rat)) (y := (y : Rat)) hl' hr'
  have lo := mix_bound (x := x) (y := y) hD (Nat.le_trans hh high)
  have hi := mix_bound (x := x) (y := y) hD high
  have le1 := Rat.natCast_le_natCast.mpr (Nat.min_le_left (mix D l x y) (mix D h x y))
  have le2 := Rat.natCast_le_natCast.mpr (Nat.min_le_right (mix D l x y) (mix D h x y))
  grind

structure Endpoints where
  goodLo : Nat
  goodHi : Nat
  fullLo : Nat
  fullHi : Nat
  discount : Nat
  penalty : Nat

def step (D : Nat) (c : Endpoints) (stay pos response : Nat) :=
  min (min (mix D c.goodLo stay pos) (mix D c.goodHi stay pos) + c.discount*response/D)
      (min (mix D c.fullLo stay pos) (mix D c.fullHi stay pos) + c.penalty)

/-- The integer row is a lower bound for the scaled saving in the actual finite
recurrence. The two density branches can use different rounding intervals. -/
theorem step_sound (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    {D A z y resp : Nat} (hD : 0<D) (c : Endpoints)
    (h0 : (z : Rat) ≤ (A : Rat)*saving K bs ds)
    (hpos : (y : Rat) ≤ (A : Rat)*mass (Exponent.positiveLaw b.u b.depth)
      (fun e => saving K bs (extend b.prime ds e)))
    (response : (resp : Rat) ≤ (A : Rat)*(b.u*(mass (Exponent.positiveLaw b.u b.depth)
      (fun e => scalarCost K bs (extend b.prime ds e))-scalarCost K bs ds)))
    (bands :
      let load := linearValue (fun d => localLoad K d b) ds
      let g := Fibre.goodDensity b.δ load
      (c.goodLo : Rat) ≤ (g*b.u)*(D : Rat) ∧ (g*b.u)*(D : Rat) ≤ (c.goodHi : Rat) ∧ c.goodHi≤D ∧
      (c.fullLo : Rat) ≤ (Fibre.cap b.δ*b.u)*(D : Rat) ∧ (Fibre.cap b.δ*b.u)*(D : Rat) ≤ (c.fullHi : Rat) ∧ c.fullHi≤D ∧
      (c.discount : Rat) ≤ (Fibre.cap b.δ-g)*(D : Rat) ∧ (c.penalty : Rat) ≤ (A : Rat)*Bellman.penalty b.δ load) :
    (step D c z y resp : Rat) ≤ (A : Rat)*saving K (b::bs) ds := by
  let L := linearValue (fun d => localLoad K d b) ds
  let g := Fibre.goodDensity b.δ L
  let cap := Fibre.cap b.δ
  let X := saving K bs ds
  let Y := mass (Exponent.positiveLaw b.u b.depth) (fun e => saving K bs (extend b.prime ds e))
  let B := b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun e => scalarCost K bs (extend b.prime ds e))-scalarCost K bs ds)
  obtain ⟨hl,hh,hDg,hf,hr,hDc,disc,pen⟩ := bands
  have good := interval (x:=z) (y:=y) hD hl hh hDg
  have full := interval (x:=z) (y:=y) hD hf hr hDc
  obtain ⟨hbad,hgood,hcap⟩ := Fibre.density_bounds (α:=L) b.δNonneg b.delta_lt
  have hgu := Rat.mul_nonneg (Rat.le_trans hbad hgood) (Rat.le_of_lt b.u_pos)
  have hgu' := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcap (Rat.le_of_lt b.u_pos)) b.cap_bound
  have hcu := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)
  have G := Bellman.kernel_mono hgu hgu' h0 hpos
  have F := Bellman.kernel_mono hcu b.cap_bound h0 hpos
  have dcap : 0≤cap-g := by dsimp [cap,g]; grind only
  change (resp : Rat)≤(A : Rat)*B at response
  change (c.discount : Rat) ≤ (cap-g)*(D : Rat) at disc
  have rh := Rat.mul_le_mul_of_nonneg_left response dcap
  have dh := Rat.mul_le_mul_of_nonneg_right disc (Rat.natCast_nonneg (a:=resp))
  have scaled : ((c.discount*resp/D : Nat) : Rat) ≤ (cap-g)*(resp : Rat) := by
    apply FixedLaw.floor_bound hD
    rw [Rat.natCast_mul]; grind only
  change (c.penalty : Rat)≤(A : Rat)*Bellman.penalty b.δ L at pen
  change Bellman.kernel g b.u z y ≤ Bellman.kernel g b.u ((A : Rat)*X) ((A : Rat)*Y) at G
  change Bellman.kernel cap b.u z y ≤ Bellman.kernel cap b.u ((A : Rat)*X) ((A : Rat)*Y) at F
  have mult (w : Rat) : Bellman.kernel w b.u ((A : Rat)*X) ((A : Rat)*Y)=(A : Rat)*Bellman.kernel w b.u X Y := by
    unfold Bellman.kernel; grind only
  have combo (w : Rat) : Bellman.kernel (w*b.u) 1 z y=Bellman.kernel w b.u z y := by simp [Bellman.kernel,Rat.mul_one]
  rw [combo] at good full
  rw [mult] at G F
  have pg := Rat.le_trans good G
  have pf := Rat.le_trans full F
  have sl := Rat.natCast_le_natCast.mpr (Nat.min_le_left
    (min (mix D c.goodLo z y) (mix D c.goodHi z y)+c.discount*resp/D)
    (min (mix D c.fullLo z y) (mix D c.fullHi z y)+c.penalty))
  have sr := Rat.natCast_le_natCast.mpr (Nat.min_le_right
    (min (mix D c.goodLo z y) (mix D c.goodHi z y)+c.discount*resp/D)
    (min (mix D c.fullLo z y) (mix D c.fullHi z y)+c.penalty))
  rw [saving_step]
  change ((step D c z y resp : Nat) : Rat) ≤ (A : Rat)*min (Bellman.kernel g b.u X Y+(cap-g)*B) (Bellman.kernel cap b.u X Y+Bellman.penalty b.δ L)
  change (step D c z y resp : Rat) ≤ _ at sl sr
  simp only [Rat.natCast_add] at sl sr
  have m1 : (step D c z y resp : Rat)≤(A : Rat)*(Bellman.kernel g b.u X Y+(cap-g)*B) := by grind only
  have m2 : (step D c z y resp : Rat)≤(A : Rat)*(Bellman.kernel cap b.u X Y+Bellman.penalty b.δ L) := by grind only
  by_cases order : Bellman.kernel g b.u X Y+(cap-g)*B ≤ Bellman.kernel cap b.u X Y+Bellman.penalty b.δ L
  · simpa only [Rat.min_def,ite_eq_left order] using m1
  · simpa only [Rat.min_def,ite_eq_right order] using m2

end CoveringSystems.SavingLedger
