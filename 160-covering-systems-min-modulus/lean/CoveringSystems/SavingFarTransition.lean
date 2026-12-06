import CoveringSystems.SavingFarBand

namespace CoveringSystems.SavingLedger.FarBand
open DivisorModel PrimeStage

def Jet (bs : List PrimeStage) (j : Nat) (f : Nat → Rat) :=
  ∀ r,0<r → ∀ ds,(∀ t∈ds,0<t) → f ds.length≤delta 13225 r j bs ds

def Gain (bs : List PrimeStage) (f : Nat → Rat) :=
  ∀ ds,(∀ t∈ds,0<t) → f ds.length≤saving 13225 bs ds

theorem Block.jet {bs tail} (B : Block bs) (stayPos : 0≤B.stay) (j : Nat)
    {f : Nat → Rat} (old : Jet tail j f) (fn : ∀ i,0≤f i) (terms : Nat)
    (w : Nat → Nat) (v : Nat → Nat → Nat)
    (weights : ∀ i,i<terms → scaled (w i)≤B.stay^bs.length*coefficient (bs.length:Rat) i*(Fibre.cap B.cap*B.hit)^i)
    (values : ∀ h i,i<terms → scaled (v h i)≤f (h*2^i)) :
    Jet (bs++tail) j (fun h => (bs.length:Rat)*farHinge B.cap (B.high:Rat)⁻¹ j h+scaled (weighted terms w (v h))) := by
  intro r rp ds pos
  let d:=Fibre.cap B.cap*B.hit
  have dn : 0≤d := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos B.below)) B.hit_nonneg
  have L (b : PrimeStage) (mem : b∈bs) := B.stages b mem
  have run := binary_increment 13225 r j bs tail stayPos dn f (old r rp)
    (fun b mem => ⟨(B.coefficients b mem).1,(B.coefficients b mem).2.2⟩) ds pos
    (farHinge B.cap (B.high:Rat)⁻¹ j ds.length) (fun b mem => by
      obtain ⟨low,high,cap,depth⟩ := L b mem
      rw [←cap]; exact far_local_lower b (Nat.le_trans B.large low) high depth r j rp ds pos)
  have out := weighted_binary bs.length terms ds.length stayPos B.stay_le dn w (v ds.length) f fn weights (values ds.length)
  exact Rat.le_trans (Rat.add_le_add_left.mpr out) run

def Block.earn {bs} (B : Block bs) (response : Nat → Rat) (h upper : Nat) :=
  let load:=(upper:Rat)*((B.low:Rat)-1)⁻¹
  if load≤B.cap then min ((Fibre.cap B.cap-Fibre.cap load)*((B.high:Rat)⁻¹*response h))
    ((B.cap-load)*Fibre.cap B.cap) else 0

theorem Block.earn_nonneg {bs} (B : Block bs) (f : Nat → Rat) (fn : ∀ h,0≤f h) (h upper : Nat) :
    0≤B.earn f h upper := by
  have hL:=B.large; have hU:=B.ordered
  dsimp only [Block.earn]; split
  · rename_i le
    have H:=Fibre.cap_mono le B.below
    have inv:=Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega : 0<B.high)))
    have left := Rat.mul_nonneg (show 0≤Fibre.cap B.cap-Fibre.cap ((upper:Rat)*((B.low:Rat)-1)⁻¹) by grind only) (Rat.mul_nonneg inv (fn h))
    have right:=Rat.mul_nonneg (show 0≤B.cap-(upper:Rat)*((B.low:Rat)-1)⁻¹ by grind only) (Rat.le_of_lt (Fibre.cap_pos B.below))
    grind
  · exact Rat.le_refl

theorem Block.gain {bs tail} (B : Block bs) (stayPos : 0≤B.stay) {f J : Nat → Rat}
    (old : Gain tail f) (fn : ∀ i,0≤f i) (jet : Jet tail 0 J) (jn : ∀ h,0≤J h)
    (upper : Nat → Nat) (encloses : ∀ h,h≤upper h) (terms : Nat) (w : Nat → Nat) (v : Nat → Nat → Nat)
    (weights : ∀ i,i<terms → scaled (w i)≤B.stay^bs.length*coefficient (bs.length:Rat) i*B.hit^i)
    (values : ∀ h i,i<terms → scaled (v h i)≤f (h*2^i)) :
    Gain (bs++tail) (fun h => scaled (weighted terms w (v h))+(bs.length:Rat)*B.stay^bs.length*B.earn J h (upper h)) := by
  intro ds pos
  let earn:=fun h => B.earn J h (upper h)
  have stage (a : List PrimeStage) (b : PrimeStage) (rest : List PrimeStage) (eq : bs=a++b::rest) (xs : List Nat) (px : ∀ x∈xs,0<x) :
      B.stay*saving 13225 (rest++tail) xs+B.hit*saving 13225 (rest++tail) (extend b.prime xs 1)+earn xs.length≤saving 13225 ((b::rest)++tail) xs := by
    have mem : b∈bs := by rw [eq]; simp
    obtain ⟨low,high,cap,depth⟩ := B.stages b mem
    obtain ⟨z,d,_⟩:=B.coefficients b mem
    apply common_saving 13225 b (rest++tail) xs z d
    let u:=(upper xs.length:Rat)*((B.low:Rat)-1)⁻¹
    have load := far_load_upper b (Nat.le_trans B.large low) low (by have := B.large; omega) depth xs px (encloses xs.length)
    have sample := later_one b (List.sublist_append_right rest tail) xs high (jn _) (jet _ (by have := b.oneLt; omega) xs px)
    change _≤u at load
    dsimp only [earn,Block.earn]; by_cases side : u≤B.cap
    · rw [ite_eq_left side,←cap]
      have hp:=B.large; have ho:=B.ordered
      exact band_reward b _ xs load (cap.symm ▸ side)
        (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega : 0<B.high)))) (jn _)) sample
    · rw [ite_eq_right side]
      have upperZero:=Rat.le_trans (show 0≤(B.high:Rat)⁻¹*J xs.length from
        Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by have := B.large; have := B.ordered; omega : 0<B.high)))) (jn _)) sample
      have g:=(Fibre.density_bounds (α:=linearValue (fun i => localLoad 13225 i b) xs) b.δNonneg b.delta_lt).2.2
      let l:=linearValue (fun i => localLoad 13225 i b) xs
      have pn : 0≤Bellman.penalty b.δ l := by
        unfold Bellman.penalty Fibre.charge; split
        · have := Rat.mul_nonneg (show 0≤b.δ-l by grind) (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind only
        · grind only
      exact ⟨Rat.mul_nonneg (by grind only) upperZero,pn⟩
  have out := weighted_binary bs.length terms ds.length stayPos B.stay_le B.hit_nonneg w (v ds.length) f fn weights (values ds.length)
  exact Rat.le_trans (Rat.add_le_add_right.mpr out) (binary_saving 13225 bs tail stayPos B.stay_le B.hit_nonneg f earn
    (fun h => B.earn_nonneg J jn h _) old stage ds pos)

end CoveringSystems.SavingLedger.FarBand
