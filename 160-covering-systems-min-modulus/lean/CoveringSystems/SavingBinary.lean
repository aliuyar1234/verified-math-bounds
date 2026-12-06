import CoveringSystems.SavingCommon

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

def binary (z d : Rat) (f : Nat → Rat) : Nat → Nat → Rat
  | 0,h => f h
  | n+1,h => z*binary z d f n h+d*binary z d f n (2*h)

private theorem probpow {z : Rat} (non : 0≤z) (prob : z≤1) (n : Nat) : z^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ]; have H := Rat.mul_le_mul_of_nonneg_right ih non; rw [Rat.one_mul] at H; exact Rat.le_trans H prob

/-- Each retained double follows either Bellman branch. Staying at the original
height also pays the per-stage amount at every point of the block. -/
theorem binary_saving (K : Nat) (bs tail : List PrimeStage) {z d : Rat} (zn : 0≤z) (prob : z≤1) (dn : 0≤d)
    (f earn : Nat → Rat) (non : ∀ h,0≤earn h)
    (endValue : ∀ ds,(∀ i∈ds,0<i) → f ds.length≤saving K tail ds)
    (stage : ∀ a b rest,bs=a++b::rest → ∀ ds,(∀ i∈ds,0<i) →
      z*saving K (rest++tail) ds+d*saving K (rest++tail) (extend b.prime ds 1)+earn ds.length≤saving K ((b::rest)++tail) ds)
    (ds : List Nat) (positive : ∀ i∈ds,0<i) :
    binary z d f bs.length ds.length+(bs.length:Rat)*z^bs.length*earn ds.length≤saving K (bs++tail) ds := by
  induction bs generalizing ds with
  | nil => simpa [binary,Rat.zero_mul,Rat.add_zero] using endValue ds positive
  | cons b bs ih =>
    have steps (a q rest) (eq : bs=a++q::rest) := stage (b::a) q rest (by rw [eq]; rfl)
    have stay := Rat.mul_le_mul_of_nonneg_left (ih steps ds positive) zn
    have grow := Rat.mul_le_mul_of_nonneg_left (ih steps (extend b.prime ds 1) (positive_extend (by have := b.oneLt; omega) positive 1)) dn
    have H := stage [] b bs rfl ds positive
    have len : (extend b.prime ds 1).length=2*ds.length := by rw [length_extend]; omega
    rw [len] at grow
    have nr : 0≤(bs.length:Rat)*z^bs.length*earn (2*ds.length) := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg zn)) (non _)
    have ng := Rat.mul_nonneg dn nr
    have bonus := Rat.mul_le_mul_of_nonneg_right (probpow zn prob (bs.length+1)) (non ds.length)
    simp only [Rat.one_mul,Rat.pow_succ] at bonus
    simp only [List.length_cons,binary,Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]
    grind only

private theorem mass_zero (m : List (Nat × Rat)) : mass m (fun _ => 0)=0 := by
  have H := mass_mul_right m (fun _ => 1) 0; simpa only [Rat.mul_zero] using H

private theorem full_lower (b : PrimeStage) {z d : Rat} (stay : z≤1-Fibre.cap b.δ*b.u)
    (double : d≤Fibre.cap b.δ*b.u*(1-b.u)) (f : Nat → Rat) (non : ∀ i,0≤f i) :
    z*f 0+d*f 1≤mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) f := by
  rw [Exponent.law_mean]
  have weight := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)
  have first : (1-b.u)*f 1≤mass (Exponent.positiveLaw b.u b.depth) f := by
    generalize b.depth=n
    cases n with
    | zero => change _≤1*f 1+0; have H := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) (non 1); grind only
    | succ n =>
      rw [Exponent.positiveLaw,mass,Exponent.mass_map_scale _ (·+1) f b.u]
      have H := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one n) (fun v => non (v+1))
      rw [mass_zero] at H
      have := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) H; grind only
  have a := Rat.mul_le_mul_of_nonneg_right stay (non 0)
  have c := Rat.mul_le_mul_of_nonneg_right double (non 1)
  have h := Rat.mul_le_mul_of_nonneg_left first weight; grind only

private theorem binary_expect (bs : List PrimeStage) {z d : Rat} (zn : 0≤z) (dn : 0≤d) (f : Nat → Rat)
    (g : List Nat → Rat) (non : ∀ ds,0≤g ds) (leaf : ∀ ds,(∀ t∈ds,0<t) → f ds.length≤g ds)
    (coef : ∀ b∈bs,z≤1-Fibre.cap b.δ*b.u ∧ d≤Fibre.cap b.δ*b.u*(1-b.u))
    (ds : List Nat) (positive : ∀ t∈ds,0<t) : binary z d f bs.length ds.length≤expectation bs g ds := by
  induction bs generalizing ds with
  | nil => exact leaf ds positive
  | cons b bs ih =>
    obtain ⟨zero,doub⟩:=coef b (by simp)
    have post (c : PrimeStage) (hc : c∈bs) := coef c (List.mem_cons_of_mem _ hc)
    have a:=Rat.mul_le_mul_of_nonneg_left (ih post ds positive) zn
    have c:=Rat.mul_le_mul_of_nonneg_left (ih post (extend b.prime ds 1) (positive_extend (by have := b.oneLt; omega) positive 1)) dn
    have nn (e : Nat) : 0≤expectation bs g (extend b.prime ds e) := by
      have h := expectation_ordered bs (ds:=extend b.prime ds e) (positive_extend (p:=b.prime) (by have := b.oneLt; omega) positive e) (f:=fun _ => 0) (g:=g) (fun xs _ => non xs)
      rwa [expectation_constant] at h
    have L:=full_lower b zero doub (fun e => expectation bs g (extend b.prime ds e)) nn
    change z*expectation bs g ds+d*expectation bs g (extend b.prime ds 1)≤_ at L
    rw [expectation_step]; refine Rat.le_trans ?_ L
    rw [length_extend] at c; change _*(binary _ _ _ _ _)+_*(binary _ _ _ _ _)≤_
    have eq : ds.length*(1+1)=2*ds.length := by omega
    rw [eq] at c; grind only

private theorem charge_prefix (K r j : Nat) (bs : List PrimeStage) (ds : List Nat) (v : Rat)
    (localBound : ∀ b∈bs,v≤chargeDelta K r j b ds) : (bs.length:Rat)*v≤delta K r j bs ds := by
  induction bs with
  | nil => change 0*v≤0-0; grind only
  | cons b bs ih =>
    have h := ih (fun q hq => localBound q (by simp [hq]))
    have m := mass_mono (law_positive b) (fun e => delta_sublist K r j bs (sublist_extend ds b.prime e))
    have c := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (delta K r j bs ds)
    simp only [Rat.one_mul,Exponent.law_total] at c
    rw [c] at m; rw [delta_step]
    have F := localBound b (by simp)
    simp only [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

theorem binary_increment (K r j : Nat) (bs tail : List PrimeStage) {z d : Rat} (zn : 0≤z) (dn : 0≤d)
    (f : Nat → Rat) (leaf : ∀ ds,(∀ t∈ds,0<t) → f ds.length≤delta K r j tail ds)
    (coef : ∀ b∈bs,z≤1-Fibre.cap b.δ*b.u ∧ d≤Fibre.cap b.δ*b.u*(1-b.u))
    (ds : List Nat) (positive : ∀ t∈ds,0<t) (v : Rat) (localBound : ∀ b∈bs,v≤chargeDelta K r j b ds) :
    (bs.length:Rat)*v+binary z d f bs.length ds.length≤delta K r j (bs++tail) ds := by
  rw [delta_concat]
  have H := charge_prefix K r j bs ds v localBound
  have F := binary_expect bs zn dn f _ (delta_nonneg K r j tail) leaf coef ds positive
  grind only

end CoveringSystems.SavingLedger
