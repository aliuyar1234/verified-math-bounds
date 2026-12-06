import CoveringSystems.SavingPrimeStep

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage

def rateBands (q : Nat) (δ l u : Rat) (c : Endpoints) :=
  let v:=(q:Rat)⁻¹
  decide ((c.goodLo:Rat)≤Fibre.goodDensity δ l*v*(Core.D:Rat) ∧
    Fibre.goodDensity δ u*v*(Core.D:Rat)≤(c.goodHi:Rat) ∧ c.goodHi≤Core.D ∧
    (c.fullLo:Rat)≤Fibre.cap δ*v*(Core.D:Rat) ∧ Fibre.cap δ*v*(Core.D:Rat)≤(c.fullHi:Rat) ∧ c.fullHi≤Core.D ∧
    (c.discount:Rat)≤(Fibre.cap δ-Fibre.goodDensity δ u)*(Core.D:Rat) ∧
    (c.penalty:Rat)≤(W:Rat)*Bellman.penalty δ u)

theorem load_bands (b : PrimeStage) {l L u : Rat} (left : l≤L) (right : L≤u) (c : Endpoints)
    (test : rateBands b.prime b.δ l u c=true) :
    (c.goodLo:Rat)≤Fibre.goodDensity b.δ L*b.u*(Core.D:Rat) ∧ Fibre.goodDensity b.δ L*b.u*(Core.D:Rat)≤(c.goodHi:Rat) ∧ c.goodHi≤Core.D ∧
    (c.fullLo:Rat)≤Fibre.cap b.δ*b.u*(Core.D:Rat) ∧ Fibre.cap b.δ*b.u*(Core.D:Rat)≤(c.fullHi:Rat) ∧ c.fullHi≤Core.D ∧
    (c.discount:Rat)≤(Fibre.cap b.δ-Fibre.goodDensity b.δ L)*(Core.D:Rat) ∧ (c.penalty:Rat)≤(W:Rat)*Bellman.penalty b.δ L := by
  obtain ⟨gl,gh,hD,fl,fh,fD,disc,pen⟩:=of_decide_eq_true test
  have gL:=Fibre.density_mono b.delta_lt left
  have gH:=Fibre.density_mono b.delta_lt right
  have mul {x y : Rat} (le : x≤y) := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt b.u_pos)) (Rat.natCast_nonneg (a:=Core.D))
  have discount:=Rat.mul_le_mul_of_nonneg_right (show Fibre.cap b.δ-Fibre.goodDensity b.δ u≤Fibre.cap b.δ-Fibre.goodDensity b.δ L by grind only)
    (Rat.natCast_nonneg (a:=Core.D))
  have pm : Bellman.penalty b.δ u≤Bellman.penalty b.δ L := by
    have hc:=Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
    have mono:=Rat.mul_le_mul_of_nonneg_right (show L-b.δ≤u-b.δ by grind only) hc
    unfold Bellman.penalty Fibre.charge
    split <;> split
    · grind only
    · grind only
    · rename_i _ hl
      have nn:=Rat.mul_nonneg (show 0≤b.δ-L by grind only) hc
      grind only
    · grind only
  exact ⟨Rat.le_trans gl (mul gL),Rat.le_trans (mul gH) gh,hD,fl,fh,fD,Rat.le_trans disc discount,
    Rat.le_trans pen (Rat.mul_le_mul_of_nonneg_left pm (Rat.natCast_nonneg (a:=W)))⟩

theorem gain_at (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) {k v : Nat}
    (depth : k≤b.depth) (long : 8≤b.depth+1) (c : Endpoints) {l u : Rat}
    (lower : l≤linearValue (fun d => localLoad 13225 d b) ds) (upper : linearValue (fun d => localLoad 13225 d b) ds≤u)
    (rates : rateBands b.prime b.δ l u c=true) (row price : Nat → Nat)
    (children : ∀ e,e≤k → (row e:Rat)≤(W:Rat)*saving 13225 bs (extend b.prime ds e))
    (future : ∀ j,j<3 → (price j:Rat)≤(W:Rat)*delta 13225 b.prime j bs ds)
    (checked : v≤step Core.D c (row 0) (positives b.prime row 0 k) (replyWord b.prime price)) :
    (v:Rat)≤(W:Rat)*saving 13225 (b::bs) ds := by
  let f:=fun e => saving 13225 bs (extend b.prime ds e)*(W:Rat)
  have nn (e : Nat) : 0≤f e := Rat.mul_nonneg (saving_nonneg ..) (Rat.natCast_nonneg (a:=W))
  have lowerRows (e : Nat) (_ : 0<e) (hi : e≤0+k) : (row e:Rat)≤f e := by
    dsimp only [f]; rw [Rat.mul_comm]; exact children e (by omega)
  have P:=positives_sound b f nn row 0 k b.depth depth lowerRows
  change _≤mass (Exponent.positiveLaw b.u b.depth) (fun i => f (0+i)) at P
  simp only [Nat.zero_add,f,mass_mul_right] at P
  have bands:=load_bands b lower upper c rates
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr checked)
    (step_sound 13225 b bs ds (by decide : 0<Core.D) c (children 0 (Nat.zero_le _))
      (Rat.mul_comm .. ▸ P) (reply_bound b bs ds long price future) bands)

end CoveringSystems.SavingLedger.RoughStage
