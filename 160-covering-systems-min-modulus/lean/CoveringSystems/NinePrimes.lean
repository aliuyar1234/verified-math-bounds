import CoveringSystems.EarlyExpectation

namespace CoveringSystems.DivisorModel
open PrimeStage

theorem scalar_append (K : Nat) (front tail : List PrimeStage) (ds : List Nat) :
    scalarCost K (front++tail) ds = scalarCost K front ds + expectation front (scalarCost K tail) ds := by
  induction front generalizing ds with
  | nil => simp [scalarCost,expectation,Rat.zero_add]
  | cons b bs ih =>
    simp only [List.cons_append,scalarCost,expectation,ih,mass_add,Bellman.kernel]; grind only

theorem scalar_single (b : PrimeStage) (ds : List Nat) : scalarCost 13225 [b] ds=priced b ds := by
  have hz : mass (Exponent.positiveLaw b.u b.depth) (fun _ => (0 : Rat)) = 0 := by
    simpa only [Rat.mul_zero] using mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) 0
  simp only [scalarCost,hz,Bellman.kernel,Rat.mul_zero,Rat.add_zero,priced,linearValue]

def priceSum (pre : List PrimeStage) : List PrimeStage → Rat
  | [] => 0
  | b::bs => earlyPrice pre b + priceSum (pre++[b]) bs

theorem scalar_priceSum (pre bs : List PrimeStage) (depth : ∀ b ∈ pre++bs, 14 ≤ b.depth)
    (caps : ∀ b ∈ bs, b.δ ≤ inverseGap b) :
    scalarCost 13225 (pre++bs) [1] ≤ scalarCost 13225 pre [1] + priceSum pre bs := by
  induction bs generalizing pre with
  | nil => simp [priceSum,Rat.add_zero]
  | cons b bs ih =>
    have he : pre++b::bs = (pre++[b])++bs := by simp
    have H := ih (pre++[b]) (he ▸ depth) (fun q hq => caps q (List.mem_cons_of_mem _ hq))
    have step := expected_early_price pre b (caps b (by simp)) (fun q hq => depth q (List.mem_append_left _ hq))
    rw [scalar_append 13225 pre [b],show scalarCost 13225 [b]=priced b from funext (scalar_single b)] at H
    rw [he,priceSum]; grind only

end CoveringSystems.DivisorModel

namespace CoveringSystems.Early
open PrimeStage DivisorModel

def resetDepth (H : Nat) (b : PrimeStage) : PrimeStage := {b with depth := H}

def initial : List PrimeStage := [
  ⟨2,by decide,0,1/10000,by decide +kernel,by decide +kernel⟩,
  ⟨3,by decide,0,1/10000,by decide +kernel,by decide +kernel⟩,
  ⟨5,by decide,0,2/10000,by decide +kernel,by decide +kernel⟩,
  ⟨7,by decide,0,5/10000,by decide +kernel,by decide +kernel⟩,
  ⟨11,by decide,0,11/10000,by decide +kernel,by decide +kernel⟩,
  ⟨13,by decide,0,16/10000,by decide +kernel,by decide +kernel⟩,
  ⟨17,by decide,0,46/10000,by decide +kernel,by decide +kernel⟩,
  ⟨19,by decide,0,44/10000,by decide +kernel,by decide +kernel⟩,
  ⟨23,by decide,0,62/10000,by decide +kernel,by decide +kernel⟩]

theorem fold_reset (H : Nat) (f : Nat → Rat) (l : Nat) (bs : List PrimeStage) (n : Nat) :
    divisorFold l f (bs.map (resetDepth H)) n = divisorFold l f bs n := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,divisorFold,ih]
    rfl

theorem atom_reset (H : Nat) (f : List Nat → Rat) (l : Nat) (bs : List PrimeStage) (n : Nat) (ds : List Nat) :
    atomFold l f (bs.map (resetDepth H)) n ds = atomFold l f bs n ds := by
  induction bs generalizing n ds with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,atomFold,ih]
    rfl

theorem price_reset (H : Nat) (pre : List PrimeStage) (b : PrimeStage) :
    earlyPrice (pre.map (resetDepth H)) (resetDepth H b) = earlyPrice pre b := by
  simp only [earlyPrice,List.map_map,fold_reset,atom_reset]; rfl

private theorem sum_reset (H : Nat) (pre bs : List PrimeStage) :
    priceSum (pre.map (resetDepth H)) (bs.map (resetDepth H)) = priceSum pre bs := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,priceSum,price_reset]
    have he : pre.map (resetDepth H) ++ [resetDepth H b] = (pre++[b]).map (resetDepth H) := by simp
    rw [he,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem priceSum_dyadic : priceSum [] initial * 2^54 ≤ 1839591907282327 := by decide +kernel

/-- All nine early primes of the actual frozen schedule, uniformly in the chosen period. -/
theorem nine_prime_bound {H : Nat} (hH : 14 ≤ H) :
    scalarCost 13225 (R4.finiteStages 23 H) [1]*2^54 ≤ 1839591907282327 := by
  let bs := initial.map (resetDepth H)
  have he : R4.finiteStages 23 H=bs := by rfl
  have hc : initial.all (fun r => decide (r.δ ≤ inverseGap r))=true := by decide +kernel
  have capOK : ∀ b ∈ bs, b.δ ≤ inverseGap b := by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact of_decide_eq_true (List.all_eq_true.mp hc r hr)
  have hh : ∀ b ∈ []++bs, 14 ≤ b.depth := by
    intro b hb
    have hm : b ∈ bs := hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    exact hH
  have hb := scalar_priceSum [] bs hh capOK
  have hs : priceSum [] bs = priceSum [] initial := sum_reset H [] initial
  rw [hs] at hb
  simp only [List.nil_append,scalarCost,Rat.zero_add] at hb
  rw [he]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hb (by decide +kernel)) priceSum_dyadic

end CoveringSystems.Early
