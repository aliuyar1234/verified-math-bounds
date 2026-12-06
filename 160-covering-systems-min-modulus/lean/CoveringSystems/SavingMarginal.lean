import CoveringSystems.SavingRoughWitness

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage BandSieve

/-- A common set of virtual layers for every sampled source prime. -/
def layers (m : List (Nat × Rat)) (f : Nat → Rat) := mass m f

def Layered (m : List (Nat × Rat)) (r : Nat) (bs : List PrimeStage) (ds : List Nat) :=
  layers m (fun i => delta 13225 r i bs ds)

def localLayered (m : List (Nat × Rat)) (r : Nat) (b : PrimeStage) (ds : List Nat) :=
  layers m (fun i => chargeDelta 13225 r i b ds)

private theorem expect_mass (bs : List PrimeStage) (ds : List Nat) (m : List (Nat × Rat)) (f : Nat → List Nat → Rat) :
    expectation bs (fun xs => mass m (fun i => f i xs)) ds=mass m (fun i => expectation bs (f i) ds) := by
  induction m with
  | nil => exact expectation_constant ..
  | cons z zs ih =>
    simp only [mass,expectation_add,ih]
    suffices expectation bs (fun xs => z.2*f z.1 xs) ds=z.2*expectation bs (f z.1) ds by rw [this]
    simp only [Rat.mul_comm z.2,expectation_scale]

theorem layered_append (pre bs : List PrimeStage) (m : List (Nat × Rat)) (r : Nat) (ds : List Nat) :
    Layered m r (pre++bs) ds=Layered m r pre ds+expectation pre (Layered m r bs) ds := by
  unfold Layered layers; rw [expect_mass,← mass_add]
  exact mass_congr m (fun i => delta_concat ..)

theorem single_layered (m : List (Nat × Rat)) (r : Nat) (b : PrimeStage) (ds : List Nat) :
    Layered m r [b] ds=localLayered m r b ds := by
  apply mass_congr; intro i; rw [delta_step]
  have all := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) 0
  simp only [Rat.mul_zero] at all
  simp only [delta,scalarCost,Rat.sub_self]
  rw [all,Rat.add_zero]

theorem integrated_step {pre : List PrimeStage} (m : List (Nat × Rat)) (r : Nat) (b : PrimeStage) (ds : List Nat)
    {old row : Rat} (earlier : old≤Layered m r pre ds) (localBound : row≤expectation pre (localLayered m r b) ds) :
    old+row≤Layered m r (pre++[b]) ds := by
  rw [layered_append,show Layered m r [b]=localLayered m r b from funext (single_layered m r b)]
  grind only

theorem layered_nonnegative (m : List (Nat × Rat)) (positive : Positive m) (r : Nat) (bs : List PrimeStage) (ds : List Nat) :
    0≤Layered m r bs ds := by
  have H := mass_mono positive (fun i => delta_nonneg 13225 r i bs ds)
  have Z := mass_mul_right m (fun _ => 1) 0
  simp only [Rat.mul_zero] at Z; rwa [Z] at H

def stencil (u : Rat) (k limit : Nat) : List (Nat × Rat) :=
  (List.range k).map (fun i => (min i limit,u^(i+1)))

theorem stencil_sum (u : Rat) (k limit : Nat) (f : Nat → Rat) :
    mass (stencil u k limit) f=((List.range k).map (fun i => u^(i+1)*f (min i limit))).sum := by
  unfold stencil; generalize List.range k=xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,mass,List.sum_cons,ih]

theorem layered_response (b : PrimeStage) (sample bs : List PrimeStage) (sub : sample.Sublist bs) (ds : List Nat)
    (k limit : Nat) (depth : k≤b.depth+1) :
    Layered (stencil b.u k limit) b.prime sample ds≤b.u*(mass (Exponent.positiveLaw b.u b.depth)
      (fun e => scalarCost 13225 bs (extend b.prime ds e))-scalarCost 13225 bs ds) := by
  unfold Layered layers; rw [stencil_sum]
  apply response_sample b sub ds depth
  intro i hi
  have mono {s t : Nat} (le : s≤t) : delta 13225 b.prime s sample ds≤delta 13225 b.prime t sample ds := by
    induction le with
    | refl => exact Rat.le_refl
    | step _ ih => exact Rat.le_trans ih (delta_increasing _ _ _ (by have := b.oneLt; omega) _ _)
  exact mono (Nat.min_le_left ..)

end CoveringSystems.SavingLedger
