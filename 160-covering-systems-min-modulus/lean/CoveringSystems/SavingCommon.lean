import CoveringSystems.SavingResponse

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

private theorem positive_mean (b : PrimeStage) (f : Nat → Rat) (non : ∀ i,0≤f i) (n : Nat) :
    0≤mass (Exponent.positiveLaw b.u n) f := by
  have H := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one n) non
  have Z := mass_mul_right (Exponent.positiveLaw b.u n) (fun _ => 1) 0
  simp only [Rat.mul_zero] at Z; rwa [Z] at H

private theorem first_mean (b : PrimeStage) (f : Nat → Rat) (non : ∀ i,0≤f i) (n : Nat) :
    (1-b.u)*f 1≤mass (Exponent.positiveLaw b.u n) f := by
  cases n with
  | zero => change _≤1*f 1+0; have H := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) (non 1); grind only
  | succ n =>
    rw [Exponent.positiveLaw,mass,Exponent.mass_map_scale _ (·+1) f b.u]
    have H := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) (positive_mean b (fun e => f (e+1)) (fun e => non (e+1)) n); grind only

private theorem atLeastOne (b : PrimeStage) (x : Rat) (pos : 0≤x) : 1≤Fibre.goodDensity b.δ x ∧ 1≤Fibre.cap b.δ := by
  have I : Fibre.cap 0=1 := by decide +kernel
  have C := Fibre.cap_mono b.δNonneg b.delta_lt; rw [I] at C
  refine ⟨?_,C⟩; unfold Fibre.goodDensity; split
  · rename_i h; have p := Fibre.cap_mono pos (by have := b.delta_lt; grind only); rwa [I] at p
  · exact C

private theorem common_kernel (b : PrimeStage) {g x d z : Rat} (atOne : 1≤g)
    (cap : g≤Fibre.cap b.δ) (non : 0≤x) (f : Nat → Rat) (positive : ∀ e,0≤f e)
    (stay : z≤1-Fibre.cap b.δ*b.u) (hit : d≤b.u*(1-b.u)) :
    z*x+d*f 1≤Bellman.kernel g b.u x (mass (Exponent.positiveLaw b.u b.depth) f) := by
  have un := Rat.le_of_lt b.u_pos
  have prob := Rat.mul_nonneg un (show 0≤1-b.u by have := b.u_le_one; grind only)
  have capU := Rat.mul_le_mul_of_nonneg_right cap un
  have zero := Rat.mul_le_mul_of_nonneg_right (show z≤1-g*b.u by grind only) non
  have lower := Rat.mul_le_mul_of_nonneg_right atOne prob
  rw [Rat.one_mul] at lower
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hit lower) (positive 1)
  have gPos : 0≤g := by grind only
  have cont := Rat.mul_le_mul_of_nonneg_left (first_mean b f positive b.depth) (Rat.mul_nonneg gPos un)
  unfold Bellman.kernel; grind only

theorem common_saving (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) {z d reward : Rat}
    (stay : z≤1-Fibre.cap b.δ*b.u) (hit : d≤b.u*(1-b.u))
    (localBound :
      let load:=linearValue (fun i => localLoad K i b) ds
      let B:=b.u*(mass (Exponent.positiveLaw b.u b.depth) (fun v => scalarCost K bs (extend b.prime ds v))-scalarCost K bs ds)
      reward≤(Fibre.cap b.δ-Fibre.goodDensity b.δ load)*B ∧ reward≤Bellman.penalty b.δ load) :
    z*saving K bs ds+d*saving K bs (extend b.prime ds 1)+reward≤saving K (b::bs) ds := by
  let load:=linearValue (fun i => localLoad K i b) ds
  let f:=fun v => saving K bs (extend b.prime ds v)
  let g:=Fibre.goodDensity b.δ load
  have nn : 0≤load := weight_nonneg _ _ (fun i => load_nonneg ..)
  obtain ⟨good,full⟩ := atLeastOne b load nn
  have c := (Fibre.density_bounds (α:=load) b.δNonneg b.delta_lt).2.2
  have pos (i : Nat) : 0≤f i := saving_nonneg ..
  have G := common_kernel b good c (saving_nonneg K bs ds) f pos stay hit
  have F := common_kernel b full (show Fibre.cap b.δ≤Fibre.cap b.δ from Rat.le_refl) (saving_nonneg K bs ds) f pos stay hit
  obtain ⟨l,r⟩ := localBound
  rw [saving_step]; dsimp only [g,load,f,linearValue] at G F l r ⊢; grind

end CoveringSystems.SavingLedger
