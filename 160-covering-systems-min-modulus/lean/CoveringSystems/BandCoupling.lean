import CoveringSystems.BandLaw

namespace CoveringSystems.BandSieve
open DivisorModel PrimeStage

private theorem positive_constant (u : Rat) (n : Nat) (x : Rat) :
    mass (Exponent.positiveLaw u n) (fun _ => x)=x := by
  have H := mass_mul_right (Exponent.positiveLaw u n) (fun _ => 1) x
  simpa only [Rat.one_mul,Exponent.positiveLaw_total] using H

private theorem base_le_mean {v : Rat} (vpos : 0≤v) (small : v≤1) (n : Nat) (f : Nat → Rat)
    (mono : ∀ i j, i≤j → f i≤f j) :
    f 0≤mass (Exponent.positiveLaw v n) f := by
  rw [← positive_constant v n (f 0)]
  exact mass_mono (Exponent.positiveLaw_positive vpos small n) (fun t => mono 0 t (Nat.zero_le _))

private theorem positive_coupling {u v : Rat} (hu : 0≤u) (uv : u≤v) (hv : v≤1) (n : Nat) (f : Nat → Rat)
    (mono : ∀ i j,i≤j → f i≤f j) :
    mass (Exponent.positiveLaw u n) f≤mass (Exponent.positiveLaw v n) f := by
  induction n generalizing f with
  | zero => exact Rat.le_refl
  | succ n ih =>
    let g (i : Nat) := f (i+1)
    have inc (i j : Nat) (h : i≤j) : g i≤g j := mono _ _ (by omega)
    have h := Rat.mul_le_mul_of_nonneg_left (ih g inc) hu
    have non := base_le_mean (Rat.le_trans hu uv) hv n g inc
    have t := Rat.mul_le_mul_of_nonneg_right uv (show 0≤mass (Exponent.positiveLaw v n) g-f 1 by
      change f 1≤_ at non; grind only)
    simp only [Exponent.positiveLaw,mass]
    rw [Exponent.mass_map_scale _ (·+1) f u,Exponent.mass_map_scale _ (·+1) f v]
    change (1-u)*f 1+u*mass (Exponent.positiveLaw u n) g ≤ (1-v)*f 1+v*mass (Exponent.positiveLaw v n) g
    grind only

theorem law_coupling (b c : PrimeStage) (sameDepth : b.depth=c.depth) (sameCap : b.δ=c.δ)
    (order : c.prime≤b.prime) (f : Nat → Rat) (mono : ∀ i j,i≤j → f i≤f j) :
    mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) f≤mass (Exponent.law c.u (Fibre.cap c.δ) c.depth) f := by
  have pb : 0<(b.prime:Rat) := Rat.natCast_pos.mpr (by have := b.oneLt; omega)
  have pc : 0<(c.prime:Rat) := Rat.natCast_pos.mpr (by have := c.oneLt; omega)
  have uv : b.u≤c.u := by
    have L := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr order) (Rat.le_of_lt b.u_pos)
    have B : (b.prime:Rat)*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt pb)
    have C : (c.prime:Rat)*c.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt pc)
    apply Rat.le_of_mul_le_mul_left _ pc
    rwa [C,← B]
  rw [sameDepth,sameCap,Exponent.law_mean,Exponent.law_mean]
  have low := Rat.le_of_lt (Fibre.cap_pos c.delta_lt)
  have h := Rat.mul_le_mul_of_nonneg_left (positive_coupling (Rat.le_of_lt b.u_pos) uv c.u_le_one c.depth f mono)
    (Rat.mul_nonneg low (Rat.le_of_lt b.u_pos))
  have base := base_le_mean (Rat.le_of_lt c.u_pos) c.u_le_one c.depth f mono
  have oz := Rat.mul_le_mul_of_nonneg_left uv low
  have order := Rat.mul_le_mul_of_nonneg_right oz (show 0≤mass (Exponent.positiveLaw c.u c.depth) f-f 0 by grind only)
  grind only

def act (b : PrimeStage) (f : Nat → Rat) (h : Nat) :=
  mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => f (h*(e+1)))

def walk : List PrimeStage → (Nat → Rat) → Nat → Rat
  | [],f => f
  | b::bs,f => act b (walk bs f)

theorem walk_eq (bs : List PrimeStage) (f : Nat → Rat) (ds : List Nat) :
    expectation bs (fun xs => f xs.length) ds=walk bs f ds.length := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    rw [expectation_step]; unfold walk act
    apply mass_congr; intro e; rw [ih,length_extend]

theorem walk_increasing (bs : List PrimeStage) (f : Nat → Rat) (mono : ∀ i j,i≤j → f i≤f j)
    (i j : Nat) (h : i≤j) : walk bs f i≤walk bs f j := by
  induction bs generalizing i j with
  | nil => exact mono _ _ h
  | cons b bs ih => exact mass_mono (law_positive b) (fun e => ih _ _ (Nat.mul_le_mul_right _ h))

theorem dominate_walk (bs : List PrimeStage) (b : PrimeStage)
    (same : ∀ c∈bs,c.depth=b.depth ∧ c.δ=b.δ ∧ b.prime≤c.prime) (f : Nat → Rat)
    (mono : ∀ i j,i≤j → f i≤f j) (h : Nat) :
    walk bs f h≤walk (List.replicate bs.length b) f h := by
  induction bs generalizing h with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    have ⟨depth,cap,order⟩ := same c (by simp)
    let g := walk (List.replicate cs.length b) f
    have first := mass_mono (law_positive c) (fun e => ih (fun q hq => same q (by simp [hq])) (h*(e+1)))
    have last := law_coupling c b depth cap order (fun e => g (h*(e+1)))
      (fun i j le => walk_increasing _ f mono _ _ (Nat.mul_le_mul_left _ (by omega)))
    exact Rat.le_trans first last

end CoveringSystems.BandSieve
